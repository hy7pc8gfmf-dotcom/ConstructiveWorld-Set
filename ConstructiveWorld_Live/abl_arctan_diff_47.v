(* ========================================================================== *)
(* Module   : abl_arctan_diff_47                                              *)
(* Mission. Assembles the arctan difference formula on the Cauchy real model. *)
(*   For pointwise-bounded x and h the node family phi_k := A(walk k) - A(x)  *)
(*   - A(w(walk k)) telescopes over the uniform qs partition, so the endpoint *)
(*   identity gives A(x+h) - A(x) == A(w(x)); alignment with the reciprocal   *)
(*   shape yields A(x+h) - A(x) == A(inv(1+(x+h)x) * h).                      *)
(* Dependencies. S01_BaseRing through S11_TP3B5; abl_arctan_diff_19;          *)
(*   abl_arctan_diff_20; abl_arctan_cert_bridge_21; abl_arctan_diff_40;       *)
(*   abl_arctan_diff_41; Stdlib QArith, List, Bool, Arith, Setoid, Lia,       *)
(*   GenericMinMax, Extraction.                                               *)
(* References. Arctangent addition formula; uniform partition of the step     *)
(*   path on the Cauchy sequence model of the reals.                          *)
(* Constructivity. All conclusions live in Set; proofs are constructive,      *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.       *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" abl_arctan_diff_47.v *)
(* ========================================================================== *)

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
Require Import abl_arctan_diff_40.
Require Import abl_arctan_diff_41.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround
               Lists.List Bool.Bool Arith.Arith.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Lia QArith.Qminmax Structures.GenericMinMax.
From Stdlib Require Import Extraction.

(* ============================================================ *)
(* [Q1] qs monotone: k <= N implies qs k <= qs N; grounds the partition bounds. *)
(* ============================================================ *)
Lemma abl9_qs_mono : forall k N : nat, (k <= N)%nat -> QleT' (qs k) (qs N).
Proof.
  intros k N. revert N.
  induction k as [| j IHj]; intros N Hk.
  - destruct N as [| m].
    + apply Qle_to_QleT'. apply Qle_refl.
    + apply Qle_to_QleT'. apply Qlt_le_weak.
      apply QltT_to_Qlt. apply abl9_qs_pos. apply NatLe_lift. lia.
  - destruct N as [| m]. { lia. }
    cbn [qs].
    apply Qle_to_QleT'. apply Qplus_le_compat.
    + apply QleT'_to_Qle. apply IHj. lia.
    + apply Qle_refl.
Defined.

(* ============================================================ *)
(* [Q2] Partition ratio lambda := qs k / qs N lies in [0,1] because 0 < qs N. *)
(* ============================================================ *)
Lemma abl9_qs_ratio_bnd : forall k N : nat,
  (1 <= N)%nat -> (k <= N)%nat ->
  (QleT' 0 (qs k / qs N)%Q * QleT' (qs k / qs N)%Q 1)%type.
Proof.
  intros k N HN Hk.
  assert (Hz0 : QltT 0 (qs N)) by (apply abl9_qs_pos; apply NatLe_lift; lia).
  assert (Hz0p : Qlt 0 (qs N)) by (apply QltT_to_Qlt; exact Hz0).
  assert (HzN0 : ~ (qs N == 0)%Q).
  { intros H0.
    assert (Hle : Qle (qs N) 0)
      by (apply QleT'_to_Qle; apply qeq_imp_qle; apply qeq_imp_qeqT; exact H0).
    exact (Qlt_not_le 0 (qs N) Hz0p Hle). }
  assert (Hk0 : Qle 0 (qs k)).
  { destruct k as [| j].
    - apply Qle_refl.
    - apply Qlt_le_weak. apply QltT_to_Qlt.
      apply abl9_qs_pos. apply NatLe_lift. lia. }
  split.
  - apply Qle_to_QleT'. unfold Qdiv. apply Qmult_le_0_compat.
    + exact Hk0.
    + apply Qlt_le_weak. apply Qinv_lt_0_compat. exact Hz0p.
  - apply Qle_to_QleT'. unfold Qdiv.
    apply (Qle_trans (qs k * Qinv (qs N)) (qs N * Qinv (qs N)) 1).
    + apply Qmult_le_compat_r.
      * exact (QleT'_to_Qle _ _ (abl9_qs_mono k N Hk)).
      * apply Qlt_le_weak. apply Qinv_lt_0_compat. exact Hz0p.
    + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT.
      apply Qmult_inv_r. exact HzN0.
Defined.

(* ============================================================ *)
(* [Q3] Convex combination absolute value bound: 0<=l<=1, |a|<=1, |b|<=1 give *)
(*   |(1-l)*a + l*b| <= 1; arithmetic core: x_n + l*h_n = (1-l)*x_n + l*(x_n+h_n). *)
(* ============================================================ *)
Lemma abl9_q_convex_abs : forall l a b : Q,
  Qle 0 l -> Qle l 1 -> Qle (Qabs a) 1 -> Qle (Qabs b) 1 ->
  QleT' (Qabs ((1 - l) * a + l * b)) 1.
Proof.
  intros l a b Hl0 Hl1 Ha Hb.
  assert (H0ml : Qle 0 (1 - l)).
  { apply (Qle_trans 0 (1 + -1) (1 - l)).
    - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
    - apply Qplus_le_compat.
      + apply Qle_refl.
      + apply (Qopp_le_compat l 1). exact Hl1. }
  apply Qle_to_QleT'.
  apply (Qle_trans (Qabs ((1 - l) * a + l * b))
                   (Qabs ((1 - l) * a) + Qabs (l * b)) 1).
  - apply Qabs_triangle.
  - apply (Qle_trans (Qabs ((1 - l) * a) + Qabs (l * b))
                     ((1 - l) * Qabs a + l * Qabs b) 1).
    + rewrite Qabs_Qmult. rewrite Qabs_Qmult.
      apply Qplus_le_compat.
      * apply (Qmult_le_compat_r (Qabs (1 - l)) (1 - l) (Qabs a)).
        -- apply (Qle_trans (Qabs (1 - l)) (1 - l) (1 - l)).
           ++ exact (QleT'_to_Qle _ _ (abl9_Qabs_le_self (1 - l) H0ml)).
           ++ apply Qle_refl.
        -- apply Qabs_nonneg.
      * apply (Qmult_le_compat_r (Qabs l) l (Qabs b)).
        -- apply (Qle_trans (Qabs l) l l).
           ++ exact (QleT'_to_Qle _ _ (abl9_Qabs_le_self l Hl0)).
           ++ apply Qle_refl.
        -- apply Qabs_nonneg.
    + apply (Qle_trans ((1 - l) * Qabs a + l * Qabs b)
                       ((1 - l) * 1 + l * 1) 1).
      * apply Qplus_le_compat.
        -- apply (Qmult_le_compat_nonneg (1 - l) (1 - l) (Qabs a) 1).
           ++ split; [exact H0ml | apply Qle_refl].
           ++ split; [apply Qabs_nonneg | exact Ha].
        -- apply (Qmult_le_compat_nonneg l l (Qabs b) 1).
           ++ split; [exact Hl0 | apply Qle_refl].
           ++ split; [apply Qabs_nonneg | exact Hb].
      * apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
Defined.

(* ============================================================ *)
(* [Q4] Step shrinkage: |l*t| <= 1/4 whenever l <= 1 and |t| <= 1/4. *)
(* ============================================================ *)
Lemma abl9_lam_h_bnd : forall (t : Q) (k N : nat),
  (1 <= N)%nat -> (k <= N)%nat -> Qle (Qabs t) (1 # 4) ->
  QleT' (Qabs ((qs k / qs N) * t)) (1 # 4).
Proof.
  intros t k N HN Hk Ht.
  destruct (abl9_qs_ratio_bnd k N HN Hk) as [Hr0 Hr1].
  apply Qle_to_QleT'.
  rewrite Qabs_Qmult.
  apply (Qle_trans (Qabs (qs k / qs N) * Qabs t) (1 * (1 # 4)) (1 # 4)).
  - apply Qmult_le_compat_nonneg.
    + split.
      * apply Qabs_nonneg.
      * apply (Qle_trans (Qabs (qs k / qs N)) (qs k / qs N) 1).
        -- exact (QleT'_to_Qle _ _
                    (abl9_Qabs_le_self (qs k / qs N) (QleT'_to_Qle _ _ Hr0))).
        -- exact (QleT'_to_Qle _ _ Hr1).
    + split.
      * apply Qabs_nonneg.
      * exact Ht.
  - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
Defined.

(* ============================================================ *)
(* [Q5] Q-level step value: qs N * ((1#1)/qs N * t) == t whenever 0 < qs N. *)
(* ============================================================ *)
Lemma abl9_hN_step_scale : forall (N : nat) (t : Q),
  (0 < qs N)%Q -> QeqT (qs N * (((1 # 1) / qs N) * t)) t.
Proof.
  intros N t Hz.
  assert (HzN0 : ~ (qs N == 0)%Q).
  { intros H0.
    assert (Hle : Qle (qs N) 0)
      by (apply QleT'_to_Qle; apply qeq_imp_qle; apply qeq_imp_qeqT; exact H0).
    exact (Qlt_not_le 0 (qs N) Hz Hle). }
  assert (Hc : (qs N * ((1 # 1) / qs N)%Q == 1)%Q).
  { unfold Qdiv. field. exact HzN0. }
  apply qeq_imp_qeqT.
  rewrite Qmult_assoc. rewrite Hc. ring.
Defined.

(* ============================================================ *)
(* [R1] Pointwise projection of walk nodes: proj(walk b s k)_n == b_n + qs k * s_n. *)
(* ============================================================ *)
Lemma abl9_walk_proj : forall (b s : Real) (k n : nat),
  QeqT (projT1 (abl9_walk b s k) n)
       (projT1 b n + qs k * projT1 s n).
Proof.
  intros b s k. induction k as [| j IHj]; intros n.
  - apply qeq_imp_qeqT. cbn [abl9_walk qs]. ring.
  - apply qeq_imp_qeqT.
    cbn [abl9_walk qs].
    rewrite (qeqT_imp_qeq _ _ (real_plus_proj (abl9_walk b s j) s n)).
    rewrite (qeqT_imp_qeq _ _ (IHj n)).
    ring.
Defined.

(* ============================================================ *)
(* [R2] Walk node domain certificate: |walk x step k| <= 1 at every n, by convexity. *)
(* ============================================================ *)
Lemma abl9_walk_dom : forall (x h : Real) (N k : nat),
  (1 <= N)%nat -> (k <= N)%nat ->
  (forall n : nat, QleT' (Qabs (projT1 x n)) 1) ->
  (forall n : nat, QleT' (Qabs (projT1 h n)) (1 # 4)) ->
  (forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1) ->
  forall n : nat,
  QleT' (Qabs (projT1 (abl9_walk x (abl9_hN_step h (qs N)) k) n)) 1.
Proof.
  intros x h N k HN Hk Hx Hh4 Hxh n.
  destruct (abl9_qs_ratio_bnd k N HN Hk) as [Hr0 Hr1].
  assert (Ew : projT1 (abl9_walk x (abl9_hN_step h (qs N)) k) n
               == projT1 x n + (qs k / qs N) * projT1 h n).
  { rewrite (qeqT_imp_qeq _ _ (abl9_walk_proj x (abl9_hN_step h (qs N)) k n)).
    unfold abl9_hN_step.
    rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_const ((1 # 1) / qs N)%Q) h n)).
    rewrite (qeqT_imp_qeq _ _ (real_const_proj ((1 # 1) / qs N)%Q n)).
    unfold Qdiv. ring. }
  apply Qle_to_QleT'.
  apply (Qle_trans (Qabs (projT1 (abl9_walk x (abl9_hN_step h (qs N)) k) n))
                   (Qabs ((1 - qs k / qs N) * projT1 x n
                          + (qs k / qs N) * projT1 (real_plus x h) n)) 1).
  - apply QleT'_to_Qle.
    apply qeq_imp_qle.
    apply abl9_Qabs_wd.
    rewrite Ew. rewrite (qeqT_imp_qeq _ _ (real_plus_proj x h n)). ring.
  - exact (QleT'_to_Qle _ _
            (abl9_q_convex_abs (qs k / qs N) (projT1 x n)
               (projT1 (real_plus x h) n)
               (QleT'_to_Qle _ _ Hr0) (QleT'_to_Qle _ _ Hr1)
               (QleT'_to_Qle _ _ (Hx n)) (QleT'_to_Qle _ _ (Hxh n)))).
Defined.

(* ============================================================ *)
(* [R3] Witness-free positivity toolkit: a transparent construction plus its *)
(*   one-shot projection lemma; the witness is constantly (1#2, 0%nat), since *)
(*   D1 gives every n the 3/4 lower bound, so eps := 1/2 stays legal throughout. *)
(* ============================================================ *)
Definition abl9_poswit (D : Real)
  (H : forall n : nat, QltT (1 # 2)%Q (projT1 D n - projT1 real_zero n)) :
  real_lt real_zero D.
Proof.
  unfold real_lt.
  exists (1 # 2)%Q.
  split.
  - reflexivity.
  - exists 0%nat. intros n _. apply H.
Defined.

Lemma abl9_poswit_proj : forall (D : Real)
  (H : forall n : nat, QltT (1 # 2)%Q (projT1 D n - projT1 real_zero n))
  (n : nat),
  QeqT (projT1 (real_inv_pos D (abl9_poswit D H)) n) (Qinv (projT1 D n)).
Proof.
  intros D H n.
  unfold abl9_poswit.
  destruct D as [u Hu].
  cbn [projT1 real_inv_pos Nat.leb].
  apply qeq_imp_qeqT. reflexivity.
Defined.

(* ============================================================ *)
(* [R4] Main positivity certificate: 0 < 1+(x+h)*x, proved pointwise from D1. *)
(* ============================================================ *)
Lemma abl9_posmain_pt : forall (x h : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hh4 : forall n : nat, QleT' (Qabs (projT1 h n)) (1 # 4)) (n : nat),
  QltT (1 # 2)%Q
    (projT1 (real_plus real_one (real_mult (real_plus x h) x)) n
     - projT1 real_zero n).
Proof.
  intros x h Hx Hh4 n.
  apply (abl9_Qlt_transfer_r (1 # 2)
           (1 + (projT1 x n + projT1 h n) * projT1 x n - 0)
           (projT1 (real_plus real_one (real_mult (real_plus x h) x)) n
            - projT1 real_zero n)).
  - rewrite (qeqT_imp_qeq _ _
               (real_plus_proj real_one (real_mult (real_plus x h) x) n)).
    rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
    rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus x h) x n)).
    rewrite (qeqT_imp_qeq _ _ (real_plus_proj x h n)).
    cbn [projT1 real_zero].
    reflexivity.
  - apply (Qlt_le_trans (1 # 2) (3 # 4)
             (1 + (projT1 x n + projT1 h n) * projT1 x n - 0)).
    + unfold Qlt. simpl. lia.
    + apply (Qle_trans (3 # 4)
               (1 + (projT1 x n + projT1 h n) * projT1 x n)
               (1 + (projT1 x n + projT1 h n) * projT1 x n - 0)).
      * apply QleT'_to_Qle.
        apply abl9_q_path_den.
        -- exact (QleT'_to_Qle _ _ (Hx n)).
        -- exact (QleT'_to_Qle _ _ (Hh4 n)).
      * apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
Defined.

Definition abl9_asem_pos_main (x h : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hh4 : forall n : nat, QleT' (Qabs (projT1 h n)) (1 # 4)) :
  real_lt real_zero (real_plus real_one (real_mult (real_plus x h) x)) :=
  abl9_poswit (real_plus real_one (real_mult (real_plus x h) x))
              (abl9_posmain_pt x h Hx Hh4).

(* ============================================================ *)
(* [R5] Walk node positivity: 0 < 1+(walk k)*x, D1 applied at (x_n, l*h_n). *)
(* ============================================================ *)
Lemma abl9_walkpos_pt : forall (x h : Real) (N k : nat),
  (1 <= N)%nat -> (k <= N)%nat ->
  (forall n : nat, QleT' (Qabs (projT1 x n)) 1) ->
  (forall n : nat, QleT' (Qabs (projT1 h n)) (1 # 4)) ->
  forall n : nat,
  QltT (1 # 2)%Q
    (projT1 (real_plus real_one
               (real_mult (abl9_walk x (abl9_hN_step h (qs N)) k) x)) n
     - projT1 real_zero n).
Proof.
  intros x h N k HN Hk Hx Hh4 n.
  assert (Ew : projT1 (abl9_walk x (abl9_hN_step h (qs N)) k) n
               == projT1 x n + (qs k / qs N) * projT1 h n).
  { rewrite (qeqT_imp_qeq _ _ (abl9_walk_proj x (abl9_hN_step h (qs N)) k n)).
    unfold abl9_hN_step.
    rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_const ((1 # 1) / qs N)%Q) h n)).
    rewrite (qeqT_imp_qeq _ _ (real_const_proj ((1 # 1) / qs N)%Q n)).
    unfold Qdiv. ring. }
  apply (abl9_Qlt_transfer_r (1 # 2)
           (1 + (projT1 x n + (qs k / qs N) * projT1 h n) * projT1 x n - 0)
           (projT1 (real_plus real_one
                      (real_mult (abl9_walk x (abl9_hN_step h (qs N)) k) x)) n
            - projT1 real_zero n)).
  - rewrite (qeqT_imp_qeq _ _
               (real_plus_proj real_one
                  (real_mult (abl9_walk x (abl9_hN_step h (qs N)) k) x) n)).
    rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
    rewrite (qeqT_imp_qeq _ _
               (real_mult_proj (abl9_walk x (abl9_hN_step h (qs N)) k) x n)).
    rewrite Ew.
    cbn [projT1 real_zero].
    reflexivity.
  - apply (Qlt_le_trans (1 # 2) (3 # 4)
             (1 + (projT1 x n + (qs k / qs N) * projT1 h n) * projT1 x n - 0)).
    + unfold Qlt. simpl. lia.
    + apply (Qle_trans (3 # 4)
               (1 + (projT1 x n + (qs k / qs N) * projT1 h n) * projT1 x n)
               (1 + (projT1 x n + (qs k / qs N) * projT1 h n) * projT1 x n - 0)).
      * apply QleT'_to_Qle.
        apply abl9_q_path_den.
        -- exact (QleT'_to_Qle _ _ (Hx n)).
        -- exact (QleT'_to_Qle _ _
                    (abl9_lam_h_bnd (projT1 h n) k N HN Hk
                       (QleT'_to_Qle _ _ (Hh4 n)))).
      * apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
Defined.

Definition abl9_walk_pos (x h : Real) (N k : nat)
  (HN : (1 <= N)%nat) (Hk : (k <= N)%nat)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hh4 : forall n : nat, QleT' (Qabs (projT1 h n)) (1 # 4)) :
  real_lt real_zero
    (real_plus real_one (real_mult (abl9_walk x (abl9_hN_step h (qs N)) k) x)) :=
  abl9_poswit
    (real_plus real_one (real_mult (abl9_walk x (abl9_hN_step h (qs N)) k) x))
    (abl9_walkpos_pt x h N k HN Hk Hx Hh4).

(* ============================================================ *)
(* [R6] One-shot projections: main-form and walk-form cases of abl9_poswit_proj. *)
(* ============================================================ *)
Lemma abl9_posmain_proj : forall (x h : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hh4 : forall n : nat, QleT' (Qabs (projT1 h n)) (1 # 4)) (n : nat),
  QeqT (projT1 (real_inv_pos (real_plus real_one (real_mult (real_plus x h) x))
                       (abl9_asem_pos_main x h Hx Hh4)) n)
       (Qinv (projT1 (real_plus real_one (real_mult (real_plus x h) x)) n)).
Proof.
  intros x h Hx Hh4 n.
  unfold abl9_asem_pos_main.
  apply abl9_poswit_proj.
Defined.

Lemma abl9_walkpos_proj : forall (x h : Real) (N k : nat)
  (HN : (1 <= N)%nat) (Hk : (k <= N)%nat)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hh4 : forall n : nat, QleT' (Qabs (projT1 h n)) (1 # 4)) (n : nat),
  QeqT (projT1 (real_inv_pos
            (real_plus real_one
               (real_mult (abl9_walk x (abl9_hN_step h (qs N)) k) x))
            (abl9_walk_pos x h N k HN Hk Hx Hh4)) n)
       (Qinv (projT1 (real_plus real_one
                     (real_mult (abl9_walk x (abl9_hN_step h (qs N)) k) x)) n)).
Proof.
  intros x h N k HN Hk Hx Hh4 n.
  unfold abl9_walk_pos.
  apply abl9_poswit_proj.
Defined.

(* ============================================================ *)
(* [R7] w-path domain certificate on walk nodes: |w(walk k)_n| <= 1 for all n, *)
(*   with f == l*h_n, discharged in one shot by abl9_wpath_pt_bnd. *)
(* ============================================================ *)
Lemma abl9_wwalk_dom : forall (x h : Real) (N k : nat)
  (HN : (1 <= N)%nat) (Hk : (k <= N)%nat)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hh4 : forall n : nat, QleT' (Qabs (projT1 h n)) (1 # 4)),
  forall n : nat,
  QleT' (Qabs (projT1
    (abl9_brg_w_real (abl9_walk x (abl9_hN_step h (qs N)) k) x
                     (abl9_walk_pos x h N k HN Hk Hx Hh4)) n)) 1.
Proof.
  intros x h N k HN Hk Hx Hh4 n.
  assert (Ew : projT1 (abl9_walk x (abl9_hN_step h (qs N)) k) n
               == projT1 x n + (qs k / qs N) * projT1 h n).
  { rewrite (qeqT_imp_qeq _ _ (abl9_walk_proj x (abl9_hN_step h (qs N)) k n)).
    unfold abl9_hN_step.
    rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_const ((1 # 1) / qs N)%Q) h n)).
    rewrite (qeqT_imp_qeq _ _ (real_const_proj ((1 # 1) / qs N)%Q n)).
    unfold Qdiv. ring. }
  assert (Hb : Qle (Qabs (projT1
    (abl9_brg_w_real (abl9_walk x (abl9_hN_step h (qs N)) k) x
                     (abl9_walk_pos x h N k HN Hk Hx Hh4)) n)) 1).
  { unfold abl9_brg_w_real.
    rewrite (qeqT_imp_qeq _ _
               (real_mult_proj
                  (real_plus (abl9_walk x (abl9_hN_step h (qs N)) k) (real_opp x))
                  (real_inv_pos
                     (real_plus real_one
                        (real_mult (abl9_walk x (abl9_hN_step h (qs N)) k) x))
                     (abl9_walk_pos x h N k HN Hk Hx Hh4)) n)).
    rewrite (qeqT_imp_qeq _ _
               (real_plus_proj (abl9_walk x (abl9_hN_step h (qs N)) k)
                  (real_opp x) n)).
    rewrite (qeqT_imp_qeq _ _ (real_opp_proj x n)).
    rewrite (qeqT_imp_qeq _ _ (abl9_walkpos_proj x h N k HN Hk Hx Hh4 n)).
    rewrite (qeqT_imp_qeq _ _
               (real_plus_proj real_one
                  (real_mult (abl9_walk x (abl9_hN_step h (qs N)) k) x) n)).
    rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
    rewrite (qeqT_imp_qeq _ _
               (real_mult_proj (abl9_walk x (abl9_hN_step h (qs N)) k) x n)).
    rewrite Ew.
    apply QleT'_to_Qle.
    apply (abl9_wpath_pt_bnd
             (projT1 x n + (qs k / qs N) * projT1 h n + - projT1 x n)
             (projT1 x n) ((qs k / qs N) * projT1 h n)
             (projT1 x n) ((qs k / qs N) * projT1 h n)).
    - exact (Hx n).
    - exact (abl9_lam_h_bnd (projT1 h n) k N HN Hk
               (QleT'_to_Qle _ _ (Hh4 n))).
    - exact (Hx n).
    - exact (abl9_lam_h_bnd (projT1 h n) k N HN Hk
               (QleT'_to_Qle _ _ (Hh4 n))).
    - apply qeq_imp_qeqT. reflexivity. }
  apply Qle_to_QleT'. exact Hb.
Defined.

(* ============================================================ *)
(* [D0] Per-node expression of phi, the node term carried with its certificates: *)
(*   phi_k := A(walk k) - A(x) - A(w(walk k)) with A = cauchy_real_arctan. *)
(* ============================================================ *)
Definition abl9_phi_at (x h : Real) (N : nat)
  (HN : (1 <= N)%nat)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hh4 : forall n : nat, QleT' (Qabs (projT1 h n)) (1 # 4))
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1)
  (k : nat) (Hk : (k <= N)%nat) : Real :=
  real_plus
    (real_plus
       (cauchy_real_arctan (abl9_walk x (abl9_hN_step h (qs N)) k)
                           (abl9_walk_dom x h N k HN Hk Hx Hh4 Hxh))
       (real_opp (cauchy_real_arctan x Hx)))
    (real_opp
       (cauchy_real_arctan
          (abl9_brg_w_real (abl9_walk x (abl9_hN_step h (qs N)) k) x
                           (abl9_walk_pos x h N k HN Hk Hx Hh4))
          (abl9_wwalk_dom x h N k HN Hk Hx Hh4))).

(* ============================================================ *)
(* [E1] Endpoint lemma, parameterized over the 0-node proof slot Hk0: *)
(*   A(x) - A(x) - A(w(x)) == 0, via real_plus_opp and the arctan zero lemma *)
(*   abl9_arctan_zero_pt; the w(x) projection carries a zero numerator factor. *)
(* ============================================================ *)
Lemma abl9_asem_endpoint : forall (x h : Real) (N : nat)
  (HN : (1 <= N)%nat)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hh4 : forall n : nat, QleT' (Qabs (projT1 h n)) (1 # 4))
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1)
  (Hk0 : (0 <= N)%nat),
  real_eq (real_plus
             (real_plus (cauchy_real_arctan x Hx)
                        (real_opp (cauchy_real_arctan x Hx)))
             (real_opp
                (cauchy_real_arctan
                   (abl9_brg_w_real x x
                      (abl9_walk_pos x h N 0%nat HN Hk0 Hx Hh4))
                   (abl9_wwalk_dom x h N 0%nat HN Hk0 Hx Hh4))))
          real_zero.
Proof.
  intros x h N HN Hx Hh4 Hxh Hk0.
  apply (real_eq_trans
           (real_plus
              (real_plus (cauchy_real_arctan x Hx)
                         (real_opp (cauchy_real_arctan x Hx)))
              (real_opp
                 (cauchy_real_arctan
                    (abl9_brg_w_real x x
                       (abl9_walk_pos x h N 0%nat HN Hk0 Hx Hh4))
                    (abl9_wwalk_dom x h N 0%nat HN Hk0 Hx Hh4))))
           (real_plus real_zero (real_opp real_zero))).
  - apply (RealSetoid.real_eq_plus_compat
             (real_plus (cauchy_real_arctan x Hx)
                        (real_opp (cauchy_real_arctan x Hx)))
             (real_opp
                (cauchy_real_arctan
                   (abl9_brg_w_real x x
                      (abl9_walk_pos x h N 0%nat HN Hk0 Hx Hh4))
                   (abl9_wwalk_dom x h N 0%nat HN Hk0 Hx Hh4)))
             real_zero
             (real_opp real_zero)).
    + exact (real_plus_opp (cauchy_real_arctan x Hx)).
    + apply (RealSetoid.real_eq_opp_compat
               (cauchy_real_arctan
                  (abl9_brg_w_real x x
                     (abl9_walk_pos x h N 0%nat HN Hk0 Hx Hh4))
                  (abl9_wwalk_dom x h N 0%nat HN Hk0 Hx Hh4))
               real_zero).
      * apply (abl9_arctan_zero_pt
                 (abl9_brg_w_real x x
                    (abl9_walk_pos x h N 0%nat HN Hk0 Hx Hh4))
                 (abl9_wwalk_dom x h N 0%nat HN Hk0 Hx Hh4)).
        intros n.
        unfold abl9_brg_w_real.
        rewrite (qeqT_imp_qeq _ _
                   (real_mult_proj
                      (real_plus x (real_opp x))
                      (real_inv_pos (real_plus real_one (real_mult x x))
                         (abl9_walk_pos x h N 0%nat HN Hk0 Hx Hh4)) n)).
        rewrite (qeqT_imp_qeq _ _ (real_plus_proj x (real_opp x) n)).
        rewrite (qeqT_imp_qeq _ _ (real_opp_proj x n)).
        rewrite (qeqT_imp_qeq _ _
                   (abl9_walkpos_proj x h N 0%nat HN Hk0 Hx Hh4 n)).
        rewrite (qeqT_imp_qeq _ _
                   (real_plus_proj real_one (real_mult x x) n)).
        rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
        rewrite (qeqT_imp_qeq _ _ (real_mult_proj x x n)).
        cbn [projT1 real_zero].
        ring.
  - apply real_eq_of_zero_diff. intros n.
    apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _
               (real_plus_proj real_zero (real_opp real_zero) n)).
    rewrite (qeqT_imp_qeq _ _ (real_opp_proj real_zero n)).
    cbn [projT1 real_zero].
    ring.
Defined.

(* ============================================================ *)
(* [M0] Rearrangement: U - V - W == 0 implies U - V == W (real_eq ring laws). *)
(* ============================================================ *)
Lemma abl9_asem_move : forall U V W : Real,
  real_eq (real_plus (real_plus U (real_opp V)) (real_opp W)) real_zero ->
  real_eq (real_plus U (real_opp V)) W.
Proof.
  intros U V W H.
  assert (Hneg : real_eq (real_plus (real_opp W) W) real_zero).
  { apply (real_eq_trans (real_plus (real_opp W) W)
             (real_plus W (real_opp W)) real_zero).
    - apply real_eq_of_zero_diff. intros n.
      apply qeq_imp_qeqT.
      rewrite (qeqT_imp_qeq _ _ (real_plus_proj (real_opp W) W n)).
      rewrite (qeqT_imp_qeq _ _ (real_plus_proj W (real_opp W) n)).
      rewrite (qeqT_imp_qeq _ _ (real_opp_proj W n)).
      cbn [projT1 real_zero].
      ring.
    - exact (real_plus_opp W). }
  apply (real_eq_trans (real_plus U (real_opp V))
          (real_plus (real_plus U (real_opp V)) real_zero) W).
  - exact (real_eq_sym (real_plus (real_plus U (real_opp V)) real_zero)
             (real_plus U (real_opp V))
             (real_plus_zero (real_plus U (real_opp V)))).
  - apply (real_eq_trans
             (real_plus (real_plus U (real_opp V)) real_zero)
             (real_plus (real_plus U (real_opp V))
                        (real_plus (real_opp W) W)) W).
    + apply (RealSetoid.real_eq_plus_compat
               (real_plus U (real_opp V)) real_zero
               (real_plus U (real_opp V)) (real_plus (real_opp W) W)).
      * apply real_eq_refl.
      * exact (real_eq_sym (real_plus (real_opp W) W) real_zero Hneg).
    + apply (real_eq_trans
               (real_plus (real_plus U (real_opp V))
                          (real_plus (real_opp W) W))
               (real_plus (real_plus (real_plus U (real_opp V)) (real_opp W)) W)
               W).
      * apply real_eq_of_zero_diff. intros n.
        apply qeq_imp_qeqT.
        rewrite (qeqT_imp_qeq _ _
                   (real_plus_proj
                      (real_plus (real_plus U (real_opp V)) (real_opp W)) W n)).
        rewrite (qeqT_imp_qeq _ _
                   (real_plus_proj (real_plus U (real_opp V)) (real_opp W) n)).
        rewrite (qeqT_imp_qeq _ _ (real_plus_proj U (real_opp V) n)).
        rewrite (qeqT_imp_qeq _ _ (real_opp_proj V n)).
        rewrite (qeqT_imp_qeq _ _
                   (real_plus_proj (real_plus U (real_opp V))
                      (real_plus (real_opp W) W) n)).
        rewrite (qeqT_imp_qeq _ _ (real_plus_proj U (real_opp V) n)).
        rewrite (qeqT_imp_qeq _ _ (real_opp_proj V n)).
        rewrite (qeqT_imp_qeq _ _ (real_plus_proj (real_opp W) W n)).
        rewrite (qeqT_imp_qeq _ _ (real_opp_proj W n)).
        cbn [projT1].
        ring.
      * apply (real_eq_trans
                 (real_plus (real_plus (real_plus U (real_opp V)) (real_opp W)) W)
                 (real_plus real_zero W) W).
        -- apply (RealSetoid.real_eq_plus_compat
                     (real_plus (real_plus U (real_opp V)) (real_opp W)) W
                     real_zero W).
           ++ exact H.
           ++ apply real_eq_refl.
        -- apply real_eq_of_zero_diff. intros n.
           apply qeq_imp_qeqT.
           rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_zero W n)).
           cbn [projT1 real_zero].
           ring.
Defined.

(* ============================================================ *)
(* [M2] Assembled main theorem (assembly main lemma): *)
(*   tightened domain with pointwise Hx / Hh4 / Hxh; the single-step slot Hstep *)
(*   is a pointwise real_eq on phi; the chain is an indexed telescoping over the *)
(*   walk nodes; endpoint E1, term transfer by direct domain match, move by M0. *)
(* ============================================================ *)
Lemma abl9_atan_diff_formula_asem : forall (x h : Real) (N : nat)
  (HN : (1 <= N)%nat)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hh4 : forall n : nat, QleT' (Qabs (projT1 h n)) (1 # 4))
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1),
  (forall (i : nat) (Hi : (i < N)%nat),
     real_eq (abl9_phi_at x h N HN Hx Hh4 Hxh (Datatypes.S i) Hi)
             (abl9_phi_at x h N HN Hx Hh4 Hxh i
                (Nat.le_trans i (Datatypes.S i) N (Nat.le_succ_diag_r i) Hi))) ->
  real_eq (real_plus (cauchy_real_arctan (real_plus x h) Hxh)
                     (real_opp (cauchy_real_arctan x Hx)))
          (cauchy_real_arctan
             (abl9_brg_w_real (real_plus x h) x (abl9_asem_pos_main x h Hx Hh4))
             (abl9_brg_wpath_dom x h
                (abl9_asem_pos_main x h Hx Hh4) Hx Hh4)).
Proof.
  intros x h N HN Hx Hh4 Hxh Hstep.
  assert (HzN0 : ~ (qs N == 0)%Q).
  { intros H0.
    assert (Hlt : Qlt 0 (qs N))
      by (apply QltT_to_Qlt; apply abl9_qs_pos; apply NatLe_lift; lia).
    assert (Hle : Qle (qs N) 0)
      by (apply QleT'_to_Qle; apply qeq_imp_qle; apply qeq_imp_qeqT; exact H0).
    exact (Qlt_not_le 0 (qs N) Hlt Hle). }
  assert (Hscale : forall t : Q,
    (qs N * (((1 # 1) / qs N) * t) == t)%Q)
    by (intros t; apply qeqT_imp_qeq; apply abl9_hN_step_scale;
        apply QltT_to_Qlt; apply abl9_qs_pos; apply NatLe_lift; lia).
  (* Chain: indexed telescoping over the walk node family; base = regular endpoint form. *)
  assert (Hk0 : (0 <= N)%nat) by (apply Nat.le_0_l).
  assert (Htel : forall (k : nat) (Hk : (k <= N)%nat),
    real_eq (abl9_phi_at x h N HN Hx Hh4 Hxh k Hk)
            (real_plus
               (real_plus (cauchy_real_arctan x Hx)
                          (real_opp (cauchy_real_arctan x Hx)))
               (real_opp
                  (cauchy_real_arctan
                     (abl9_brg_w_real x x
                        (abl9_walk_pos x h N 0%nat HN Hk0 Hx Hh4))
                     (abl9_wwalk_dom x h N 0%nat HN Hk0 Hx Hh4))))).
  { intro k. induction k as [| j IHj]; intro Hk.
    - (* k = 0: A slot by abl9_arctan_wd_real, w slot by pointwise projections. *)
      apply (real_eq_trans
               (abl9_phi_at x h N HN Hx Hh4 Hxh 0%nat Hk)
               (real_plus
                  (real_plus
                     (cauchy_real_arctan x
                        (abl9_walk_dom x h N 0%nat HN Hk Hx Hh4 Hxh))
                     (real_opp (cauchy_real_arctan x Hx)))
                  (real_opp
                     (cauchy_real_arctan
                        (abl9_brg_w_real x x
                           (abl9_walk_pos x h N 0%nat HN Hk Hx Hh4))
                        (abl9_wwalk_dom x h N 0%nat HN Hk Hx Hh4))))
               (real_plus
                  (real_plus (cauchy_real_arctan x Hx)
                             (real_opp (cauchy_real_arctan x Hx)))
                  (real_opp
                     (cauchy_real_arctan
                        (abl9_brg_w_real x x
                           (abl9_walk_pos x h N 0%nat HN Hk0 Hx Hh4))
                        (abl9_wwalk_dom x h N 0%nat HN Hk0 Hx Hh4))))).
      + apply real_eq_refl.
      + apply (RealSetoid.real_eq_plus_compat
                 (real_plus
                    (cauchy_real_arctan x
                       (abl9_walk_dom x h N 0%nat HN Hk Hx Hh4 Hxh))
                    (real_opp (cauchy_real_arctan x Hx)))
                 (real_opp
                    (cauchy_real_arctan
                       (abl9_brg_w_real x x
                          (abl9_walk_pos x h N 0%nat HN Hk Hx Hh4))
                       (abl9_wwalk_dom x h N 0%nat HN Hk Hx Hh4)))
                 (real_plus (cauchy_real_arctan x Hx)
                            (real_opp (cauchy_real_arctan x Hx)))
                 (real_opp
                    (cauchy_real_arctan
                       (abl9_brg_w_real x x
                          (abl9_walk_pos x h N 0%nat HN Hk0 Hx Hh4))
                       (abl9_wwalk_dom x h N 0%nat HN Hk0 Hx Hh4)))).
        * apply (RealSetoid.real_eq_plus_compat
                   (cauchy_real_arctan x
                      (abl9_walk_dom x h N 0%nat HN Hk Hx Hh4 Hxh))
                   (real_opp (cauchy_real_arctan x Hx))
                   (cauchy_real_arctan x Hx)
                   (real_opp (cauchy_real_arctan x Hx))).
          -- apply (abl9_arctan_wd_real x x
                       (abl9_walk_dom x h N 0%nat HN Hk Hx Hh4 Hxh) Hx).
             intros n. reflexivity.
          -- apply real_eq_refl.
        * apply (RealSetoid.real_eq_opp_compat
                   (cauchy_real_arctan
                      (abl9_brg_w_real x x
                         (abl9_walk_pos x h N 0%nat HN Hk Hx Hh4))
                      (abl9_wwalk_dom x h N 0%nat HN Hk Hx Hh4))
                   (cauchy_real_arctan
                      (abl9_brg_w_real x x
                         (abl9_walk_pos x h N 0%nat HN Hk0 Hx Hh4))
                      (abl9_wwalk_dom x h N 0%nat HN Hk0 Hx Hh4))).
          apply (abl9_arctan_wd_real
                   (abl9_brg_w_real x x
                      (abl9_walk_pos x h N 0%nat HN Hk Hx Hh4))
                   (abl9_brg_w_real x x
                      (abl9_walk_pos x h N 0%nat HN Hk0 Hx Hh4))
                   (abl9_wwalk_dom x h N 0%nat HN Hk Hx Hh4)
                   (abl9_wwalk_dom x h N 0%nat HN Hk0 Hx Hh4)).
          intros n.
          unfold abl9_brg_w_real.
          rewrite (qeqT_imp_qeq _ _
                     (real_mult_proj
                        (real_plus x (real_opp x))
                        (real_inv_pos (real_plus real_one (real_mult x x))
                           (abl9_walk_pos x h N 0%nat HN Hk Hx Hh4)) n)).
          rewrite (qeqT_imp_qeq _ _ (real_plus_proj x (real_opp x) n)).
          rewrite (qeqT_imp_qeq _ _ (real_opp_proj x n)).
          rewrite (qeqT_imp_qeq _ _
                     (abl9_walkpos_proj x h N 0%nat HN Hk Hx Hh4 n)).
          rewrite (qeqT_imp_qeq _ _
                     (real_mult_proj
                        (real_plus x (real_opp x))
                        (real_inv_pos (real_plus real_one (real_mult x x))
                           (abl9_walk_pos x h N 0%nat HN Hk0 Hx Hh4)) n)).
          rewrite (qeqT_imp_qeq _ _ (real_plus_proj x (real_opp x) n)).
          rewrite (qeqT_imp_qeq _ _ (real_opp_proj x n)).
          rewrite (qeqT_imp_qeq _ _
                     (abl9_walkpos_proj x h N 0%nat HN Hk0 Hx Hh4 n)).
          rewrite (qeqT_imp_qeq _ _
                     (real_plus_proj real_one (real_mult x x) n)).
          rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
          rewrite (qeqT_imp_qeq _ _ (real_mult_proj x x n)).
          cbn [projT1].
          ring.
    - apply (real_eq_trans
               (abl9_phi_at x h N HN Hx Hh4 Hxh (Datatypes.S j) Hk)
               (abl9_phi_at x h N HN Hx Hh4 Hxh j
                  (Nat.le_trans j (Datatypes.S j) N (Nat.le_succ_diag_r j) Hk))
               (real_plus
                  (real_plus (cauchy_real_arctan x Hx)
                             (real_opp (cauchy_real_arctan x Hx)))
                  (real_opp
                     (cauchy_real_arctan
                        (abl9_brg_w_real x x
                           (abl9_walk_pos x h N 0%nat HN Hk0 Hx Hh4))
                        (abl9_wwalk_dom x h N 0%nat HN Hk0 Hx Hh4))))).
      + exact (Hstep j Hk).
      + exact (IHj (Nat.le_trans j (Datatypes.S j) N (Nat.le_succ_diag_r j) Hk)). }
  assert (HTop : real_eq (abl9_phi_at x h N HN Hx Hh4 Hxh N (Nat.le_refl N))
                         (real_plus
                            (real_plus (cauchy_real_arctan x Hx)
                                       (real_opp (cauchy_real_arctan x Hx)))
                            (real_opp
                               (cauchy_real_arctan
                                  (abl9_brg_w_real x x
                                     (abl9_walk_pos x h N 0%nat HN Hk0 Hx Hh4))
                                  (abl9_wwalk_dom x h N 0%nat HN Hk0 Hx Hh4)))))
    by (apply Htel; apply Nat.le_refl).
  (* Term transfer: phi_N to the target LHS with main-form w (direct domain match). *)
  assert (Htr : real_eq (abl9_phi_at x h N HN Hx Hh4 Hxh N (Nat.le_refl N))
                        (real_plus
                           (real_plus (cauchy_real_arctan (real_plus x h) Hxh)
                                      (real_opp (cauchy_real_arctan x Hx)))
                           (real_opp
                              (cauchy_real_arctan
                                 (abl9_brg_w_real (real_plus x h) x
                                    (abl9_asem_pos_main x h Hx Hh4))
                                 (abl9_brg_wpath_dom x h
                                    (abl9_asem_pos_main x h Hx Hh4)
                                    Hx Hh4))))).
  { apply (RealSetoid.real_eq_plus_compat
             (real_plus
                (cauchy_real_arctan (abl9_walk x (abl9_hN_step h (qs N)) N)
                   (abl9_walk_dom x h N N HN (Nat.le_refl N) Hx Hh4 Hxh))
                (real_opp (cauchy_real_arctan x Hx)))
             (real_opp
                (cauchy_real_arctan
                   (abl9_brg_w_real (abl9_walk x (abl9_hN_step h (qs N)) N) x
                      (abl9_walk_pos x h N N HN (Nat.le_refl N) Hx Hh4))
                   (abl9_wwalk_dom x h N N HN (Nat.le_refl N) Hx Hh4)))
             (real_plus (cauchy_real_arctan (real_plus x h) Hxh)
                        (real_opp (cauchy_real_arctan x Hx)))
             (real_opp
                (cauchy_real_arctan
                   (abl9_brg_w_real (real_plus x h) x
                      (abl9_asem_pos_main x h Hx Hh4))
                   (abl9_brg_wpath_dom x h
                      (abl9_asem_pos_main x h Hx Hh4) Hx Hh4)))).
    - apply (RealSetoid.real_eq_plus_compat
               (cauchy_real_arctan (abl9_walk x (abl9_hN_step h (qs N)) N)
                  (abl9_walk_dom x h N N HN (Nat.le_refl N) Hx Hh4 Hxh))
               (real_opp (cauchy_real_arctan x Hx))
               (cauchy_real_arctan (real_plus x h) Hxh)
               (real_opp (cauchy_real_arctan x Hx))).
      + apply (abl9_arctan_wd_real
                 (abl9_walk x (abl9_hN_step h (qs N)) N) (real_plus x h)
                 (abl9_walk_dom x h N N HN (Nat.le_refl N) Hx Hh4 Hxh) Hxh).
        intros n.
        transitivity (projT1 x n + projT1 h n).
        * rewrite (qeqT_imp_qeq _ _
                     (abl9_walk_proj x (abl9_hN_step h (qs N)) N n)).
          unfold abl9_hN_step.
          rewrite (qeqT_imp_qeq _ _
                     (real_mult_proj (real_const ((1 # 1) / qs N)%Q) h n)).
          rewrite (qeqT_imp_qeq _ _
                     (real_const_proj ((1 # 1) / qs N)%Q n)).
          rewrite (Hscale (projT1 h n)).
          reflexivity.
        * symmetry. apply qeqT_imp_qeq. apply real_plus_proj.
      + apply real_eq_refl.
    - apply (RealSetoid.real_eq_opp_compat
               (cauchy_real_arctan
                  (abl9_brg_w_real (abl9_walk x (abl9_hN_step h (qs N)) N) x
                     (abl9_walk_pos x h N N HN (Nat.le_refl N) Hx Hh4))
                  (abl9_wwalk_dom x h N N HN (Nat.le_refl N) Hx Hh4))
               (cauchy_real_arctan
                  (abl9_brg_w_real (real_plus x h) x
                     (abl9_asem_pos_main x h Hx Hh4))
                  (abl9_brg_wpath_dom x h
                     (abl9_asem_pos_main x h Hx Hh4) Hx Hh4))).
      + apply (abl9_arctan_wd_real
                 (abl9_brg_w_real (abl9_walk x (abl9_hN_step h (qs N)) N) x
                    (abl9_walk_pos x h N N HN (Nat.le_refl N) Hx Hh4))
                 (abl9_brg_w_real (real_plus x h) x
                    (abl9_asem_pos_main x h Hx Hh4))
                 (abl9_wwalk_dom x h N N HN (Nat.le_refl N) Hx Hh4)
                 (abl9_brg_wpath_dom x h
                    (abl9_asem_pos_main x h Hx Hh4) Hx Hh4)).
        intros n.
        unfold abl9_brg_w_real.
        rewrite (qeqT_imp_qeq _ _
                   (real_mult_proj
                      (real_plus (abl9_walk x (abl9_hN_step h (qs N)) N)
                                 (real_opp x))
                      (real_inv_pos
                         (real_plus real_one
                            (real_mult (abl9_walk x (abl9_hN_step h (qs N)) N) x))
                         (abl9_walk_pos x h N N HN (Nat.le_refl N) Hx Hh4)) n)).
        rewrite (qeqT_imp_qeq _ _
                   (real_plus_proj (abl9_walk x (abl9_hN_step h (qs N)) N)
                      (real_opp x) n)).
        rewrite (qeqT_imp_qeq _ _ (real_opp_proj x n)).
        rewrite (qeqT_imp_qeq _ _
                   (abl9_walkpos_proj x h N N HN (Nat.le_refl N) Hx Hh4 n)).
        rewrite (qeqT_imp_qeq _ _
                   (real_plus_proj real_one
                      (real_mult (abl9_walk x (abl9_hN_step h (qs N)) N) x) n)).
        rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
        rewrite (qeqT_imp_qeq _ _
                   (real_mult_proj (abl9_walk x (abl9_hN_step h (qs N)) N) x n)).
        rewrite (qeqT_imp_qeq _ _
                   (real_mult_proj
                      (real_plus (real_plus x h) (real_opp x))
                      (real_inv_pos
                         (real_plus real_one (real_mult (real_plus x h) x))
                         (abl9_asem_pos_main x h Hx Hh4)) n)).
        rewrite (qeqT_imp_qeq _ _
                   (real_plus_proj (real_plus x h) (real_opp x) n)).
        rewrite (qeqT_imp_qeq _ _ (real_opp_proj x n)).
        rewrite (qeqT_imp_qeq _ _ (abl9_posmain_proj x h Hx Hh4 n)).
        rewrite (qeqT_imp_qeq _ _
                   (real_plus_proj real_one (real_mult (real_plus x h) x) n)).
        rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
        rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus x h) x n)).
        rewrite (qeqT_imp_qeq _ _ (real_plus_proj x h n)).
        rewrite (qeqT_imp_qeq _ _
                   (abl9_walk_proj x (abl9_hN_step h (qs N)) N n)).
        unfold abl9_hN_step.
        rewrite (qeqT_imp_qeq _ _
                   (real_mult_proj (real_const ((1 # 1) / qs N)%Q) h n)).
        rewrite (qeqT_imp_qeq _ _
                   (real_const_proj ((1 # 1) / qs N)%Q n)).
        rewrite (Hscale (projT1 h n)).
        ring. }
  (* Closing: LHS + main-form w == 0. *)
  assert (Hfin : real_eq
    (real_plus
       (real_plus (cauchy_real_arctan (real_plus x h) Hxh)
                  (real_opp (cauchy_real_arctan x Hx)))
       (real_opp
          (cauchy_real_arctan
             (abl9_brg_w_real (real_plus x h) x (abl9_asem_pos_main x h Hx Hh4))
             (abl9_brg_wpath_dom x h
                (abl9_asem_pos_main x h Hx Hh4) Hx Hh4))))
    real_zero).
  { apply (real_eq_trans
             (real_plus
                (real_plus (cauchy_real_arctan (real_plus x h) Hxh)
                           (real_opp (cauchy_real_arctan x Hx)))
                (real_opp
                   (cauchy_real_arctan
                      (abl9_brg_w_real (real_plus x h) x
                         (abl9_asem_pos_main x h Hx Hh4))
                      (abl9_brg_wpath_dom x h
                         (abl9_asem_pos_main x h Hx Hh4) Hx Hh4))))
             (abl9_phi_at x h N HN Hx Hh4 Hxh N (Nat.le_refl N))).
    - apply real_eq_sym. exact Htr.
    - apply (real_eq_trans
               (abl9_phi_at x h N HN Hx Hh4 Hxh N (Nat.le_refl N))
               (real_plus
                  (real_plus (cauchy_real_arctan x Hx)
                             (real_opp (cauchy_real_arctan x Hx)))
                  (real_opp
                     (cauchy_real_arctan
                        (abl9_brg_w_real x x
                           (abl9_walk_pos x h N 0%nat HN Hk0 Hx Hh4))
                        (abl9_wwalk_dom x h N 0%nat HN Hk0 Hx Hh4))))
               real_zero).
      + exact HTop.
      + exact (abl9_asem_endpoint x h N HN Hx Hh4 Hxh Hk0). }
  exact (abl9_asem_move (cauchy_real_arctan (real_plus x h) Hxh)
                        (cauchy_real_arctan x Hx)
                        (cauchy_real_arctan
                           (abl9_brg_w_real (real_plus x h) x
                              (abl9_asem_pos_main x h Hx Hh4))
                           (abl9_brg_wpath_dom x h
                              (abl9_asem_pos_main x h Hx Hh4) Hx Hh4))
                        Hfin).
Defined.

(* ============================================================ *)
(* [M3dom] Domain certificate of the reciprocal RHS form (real_inv_pos * h): *)
(*   |Qinv(D_n) * h_n| <= 1 for all n; one shot via abl9_wpath_pt_bnd with f := h_n. *)
(* ============================================================ *)
Lemma abl9_invform_dom : forall (x h : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hh4 : forall n : nat, QleT' (Qabs (projT1 h n)) (1 # 4))
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1),
  forall n : nat,
  QleT' (Qabs (projT1
    (real_mult (real_inv_pos (real_plus real_one (real_mult (real_plus x h) x))
                             (abl9_asem_pos_main x h Hx Hh4)) h) n)) 1.
Proof.
  intros x h Hx Hh4 Hxh n.
  apply Qle_to_QleT'.
  assert (Eproj : projT1
    (real_mult (real_inv_pos (real_plus real_one (real_mult (real_plus x h) x))
                             (abl9_asem_pos_main x h Hx Hh4)) h) n
    == Qinv (1 + (projT1 x n + projT1 h n) * projT1 x n) * projT1 h n).
  { rewrite (qeqT_imp_qeq _ _
               (real_mult_proj
                  (real_inv_pos (real_plus real_one (real_mult (real_plus x h) x))
                                (abl9_asem_pos_main x h Hx Hh4)) h n)).
    rewrite (qeqT_imp_qeq _ _ (abl9_posmain_proj x h Hx Hh4 n)).
    rewrite (qeqT_imp_qeq _ _
               (real_plus_proj real_one (real_mult (real_plus x h) x) n)).
    rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
    rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus x h) x n)).
    rewrite (qeqT_imp_qeq _ _ (real_plus_proj x h n)).
    reflexivity. }
  rewrite Eproj.
  apply (Qle_trans (Qabs (Qinv (1 + (projT1 x n + projT1 h n) * projT1 x n)
                             * projT1 h n))
                   (Qabs (projT1 h n
                             * Qinv (1 + (projT1 x n + projT1 h n) * projT1 x n)))
                   1).
  - apply QleT'_to_Qle.
    apply qeq_imp_qle.
    apply abl9_Qabs_wd. apply Qmult_comm.
  - apply QleT'_to_Qle.
    apply (abl9_wpath_pt_bnd (projT1 h n) (projT1 x n) (projT1 h n)
             (projT1 x n) (projT1 h n)).
    + exact (Hx n).
    + exact (Hh4 n).
    + exact (Hx n).
    + exact (Hh4 n).
    + apply qeq_imp_qeqT. ring.
Defined.

(* ============================================================ *)
(* [M3] Reciprocal RHS form of the main theorem (closes the second use site): *)
(*   A(x+h) - A(x) == A(inv(1+(x+h)x) * h); domain by M3dom directly. *)
(* ============================================================ *)
Lemma abl9_atan_diff_formula_inv : forall (x h : Real) (N : nat)
  (HN : (1 <= N)%nat)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hh4 : forall n : nat, QleT' (Qabs (projT1 h n)) (1 # 4))
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1),
  (forall (i : nat) (Hi : (i < N)%nat),
     real_eq (abl9_phi_at x h N HN Hx Hh4 Hxh (Datatypes.S i) Hi)
             (abl9_phi_at x h N HN Hx Hh4 Hxh i
                (Nat.le_trans i (Datatypes.S i) N (Nat.le_succ_diag_r i) Hi))) ->
  real_eq (real_plus (cauchy_real_arctan (real_plus x h) Hxh)
                     (real_opp (cauchy_real_arctan x Hx)))
          (cauchy_real_arctan
             (real_mult (real_inv_pos (real_plus real_one
                          (real_mult (real_plus x h) x))
                             (abl9_asem_pos_main x h Hx Hh4)) h)
             (abl9_invform_dom x h Hx Hh4 Hxh)).
Proof.
  intros x h N HN Hx Hh4 Hxh Hstep.
  apply (real_eq_trans
           (real_plus (cauchy_real_arctan (real_plus x h) Hxh)
                      (real_opp (cauchy_real_arctan x Hx)))
           (cauchy_real_arctan
              (abl9_brg_w_real (real_plus x h) x (abl9_asem_pos_main x h Hx Hh4))
              (abl9_brg_wpath_dom x h
                 (abl9_asem_pos_main x h Hx Hh4) Hx Hh4))
           (cauchy_real_arctan
              (real_mult (real_inv_pos (real_plus real_one
                           (real_mult (real_plus x h) x))
                              (abl9_asem_pos_main x h Hx Hh4)) h)
              (abl9_invform_dom x h Hx Hh4 Hxh))).
  - exact (abl9_atan_diff_formula_asem x h N HN Hx Hh4 Hxh Hstep).
  - apply (abl9_arctan_wd_real
             (abl9_brg_w_real (real_plus x h) x (abl9_asem_pos_main x h Hx Hh4))
             (real_mult (real_inv_pos (real_plus real_one
                          (real_mult (real_plus x h) x))
                             (abl9_asem_pos_main x h Hx Hh4)) h)
             (abl9_brg_wpath_dom x h
                (abl9_asem_pos_main x h Hx Hh4) Hx Hh4)
             (abl9_invform_dom x h Hx Hh4 Hxh)).
    intros n.
    unfold abl9_brg_w_real.
    rewrite (qeqT_imp_qeq _ _
               (real_mult_proj
                  (real_plus (real_plus x h) (real_opp x))
                  (real_inv_pos (real_plus real_one (real_mult (real_plus x h) x))
                     (abl9_asem_pos_main x h Hx Hh4)) n)).
    rewrite (qeqT_imp_qeq _ _
               (real_plus_proj (real_plus x h) (real_opp x) n)).
    rewrite (qeqT_imp_qeq _ _ (real_opp_proj x n)).
    rewrite (qeqT_imp_qeq _ _
               (real_mult_proj
                  (real_inv_pos (real_plus real_one (real_mult (real_plus x h) x))
                                (abl9_asem_pos_main x h Hx Hh4)) h n)).
    rewrite (qeqT_imp_qeq _ _ (abl9_posmain_proj x h Hx Hh4 n)).
    rewrite (qeqT_imp_qeq _ _
               (real_plus_proj real_one (real_mult (real_plus x h) x) n)).
    rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
    rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus x h) x n)).
    rewrite (qeqT_imp_qeq _ _ (real_plus_proj x h n)).
    ring.
Defined.

(* ============================================================ *)
(* Final checks: assumption surface and extraction audit. *)
(*   Tally: 18 Lemmas, 18 Defined closures, 18 Print Assumptions statements. *)
(*   Definitions: abl9_poswit / abl9_asem_pos_main / abl9_walk_pos; *)
(*   abl9_phi_at and abl9_hN_step are upstream definitions without closures. *)
(* ============================================================ *)
Print Assumptions abl9_qs_mono.
Print Assumptions abl9_qs_ratio_bnd.
Print Assumptions abl9_q_convex_abs.
Print Assumptions abl9_lam_h_bnd.
Print Assumptions abl9_hN_step_scale.
Print Assumptions abl9_walk_proj.
Print Assumptions abl9_walk_dom.
Print Assumptions abl9_poswit_proj.
Print Assumptions abl9_posmain_pt.
Print Assumptions abl9_walkpos_pt.
Print Assumptions abl9_posmain_proj.
Print Assumptions abl9_walkpos_proj.
Print Assumptions abl9_wwalk_dom.
Print Assumptions abl9_asem_endpoint.
Print Assumptions abl9_asem_move.
Print Assumptions abl9_atan_diff_formula_asem.
Print Assumptions abl9_invform_dom.
Print Assumptions abl9_atan_diff_formula_inv.

(* Extraction audit (criterion: Obj.magic count 0 in the output). *)
Recursive Extraction abl9_atan_diff_formula_asem.
Recursive Extraction abl9_atan_diff_formula_inv.
