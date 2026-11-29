(* ========================================================================= *)
(* Module   : abl_arctan_diff_47                                            *)
(* Mission. Assembly of the arctan difference formula for Cauchy reals:     *)
(*    for pointwise |x| <= 1 and |h| <= 1/4, the increment A(x+h) - A(x)    *)
(*    of the Cauchy arctan value A equals the arctan value at the path      *)
(*    quotient w(x+h,x) := ((x+h)-x)*inv(1+(x+h)*x), and also at the        *)
(*    inverse form inv(1+(x+h)*x)*h by pointwise alignment.  The chain is   *)
(*    an indexed telescoping over t_k = x + (qs k / qs N) * h whose         *)
(*    endpoint vanishes; node domains |t_k| <= 1 follow by convexity.       *)
(* Dependencies. S01_BaseRing (Id/NatLe); S02_CauchyComplete (Real,         *)
(*    real_eq/real_lt, QltT/QleT'/QeqT bridges, projections); S03_QExp     *)
(*    (real_inv_pos); S07 (RealSetoid compat); S11 (cauchy_real_arctan,    *)
(*    b3r_one_proj); abl_arctan_diff_19/20 (rational engine:               *)
(*    abl9_q_path_den, abl9_Qlt_transfer_r, abl9_arctan_wd_real);          *)
(*    abl_arctan_cert_bridge_21 (abl9_brg_w_real); abl_arctan_diff_40      *)
(*    (abl9_wpath_pt_bnd, abl9_brg_wpath_dom); abl_arctan_diff_41          *)
(*    (qs, abl9_qs_pos, abl9_walk, abl9_hN_step); Stdlib QArith, Arith,    *)
(*    Setoid, Morphisms, Lia, Extraction.                                  *)
(* References. The arctan addition chain; the denominator bound            *)
(*    3/4 <= 1+(a+t)*a (abl_arctan_diff_20); path certificate diff_40.     *)
(* Constructivity. Statement faces are Set-sorted (QltT/QeqT/QleT' order   *)
(*    and equality faces, NatLe index faces, real_eq/real_lt real faces);  *)
(*    the only Set-embedded predicate position is the landed S02 real_lt   *)
(*    sigT shape (QltT inside sigT with the Set product And), mirrored     *)
(*    unchanged; all items end Defined so Set conclusion faces extract;    *)
(*    no pure-Prop statement, hence no Qed; constructive Prop reasoning    *)
(*    stays in proof bodies; zero axioms, admits, classical logic.         *)
(* Build. rocq c -native-compiler no -q -Q <live world root> ""            *)
(*    abl_arctan_diff_47.v (r237 compile driver, sandbox copy).            *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
Require Import S11_TP3B5.
Require Import abl_arctan_diff_19.
Require Import abl_arctan_diff_20.
Require Import abl_arctan_cert_bridge_21.
Require Import abl_arctan_diff_40.
Require Import abl_arctan_diff_41.
From Stdlib Require Import QArith.QArith QArith.Qabs Arith.Arith.
From Stdlib Require Import Setoid Morphisms Lia.
From Stdlib Require Import Extraction.

(* ============================================================ *)
(* Subdivision ratio: 0 <= qs k / qs N <= 1 whenever 1 <= N and    *)
(*   k <= N.  Stated as two decidable QleT' faces so consumers    *)
(*   take the lower and the upper bound separately.               *)
(* ============================================================ *)

Lemma abl9_qs_mono : forall k N : nat, NatLe k N -> QleT' (qs k) (qs N).
Proof.
  intros k N. revert N.
  induction k as [| j IHj]; intros N Hk.
  - destruct N as [| m].
    + apply qleT'_refl.
    + apply Qle_to_QleT'. apply Qlt_le_weak. apply QltT_to_Qlt.
      apply abl9_qs_pos. apply NatLe_lift. lia.
  - destruct N as [| m].
    + unfold NatLe in Hk. cbn [Nat.leb] in Hk. inversion Hk.
    + cbn [qs]. apply Qle_to_QleT'. apply Qplus_le_compat.
      * apply QleT'_to_Qle. apply IHj. apply NatLe_lift.
        pose proof (NatLe_drop_le (Datatypes.S j) (Datatypes.S m) Hk). lia.
      * apply Qle_refl.
Defined.

Lemma abl9_qs_ratio_lo : forall k N : nat,
  NatLe 1 N -> NatLe k N -> QleT' 0 (qs k / qs N)%Q.
Proof.
  intros k N HN Hk.
  assert (Hz0 : QltT 0 (qs N)) by (apply abl9_qs_pos; exact HN).
  assert (Hk0 : Qle 0 (qs k)).
  { destruct k as [| j].
    - apply Qle_refl.
    - apply Qlt_le_weak. apply QltT_to_Qlt. apply abl9_qs_pos.
      apply NatLe_lift. lia. }
  apply Qle_to_QleT'. unfold Qdiv. apply Qmult_le_0_compat.
  - exact Hk0.
  - apply Qlt_le_weak. apply Qinv_lt_0_compat. apply QltT_to_Qlt. exact Hz0.
Defined.

Lemma abl9_qs_ratio_hi : forall k N : nat,
  NatLe 1 N -> NatLe k N -> QleT' (qs k / qs N)%Q 1.
Proof.
  intros k N HN Hk.
  assert (Hz0 : QltT 0 (qs N)) by (apply abl9_qs_pos; exact HN).
  assert (HzN0 : ~ (qs N == 0)%Q).
  { intros H0.
    assert (Hle : Qle (qs N) 0)
      by (apply QleT'_to_Qle; apply qeq_imp_qle; apply qeq_imp_qeqT; exact H0).
    exact (Qlt_not_le 0 (qs N) (QltT_to_Qlt 0 (qs N) Hz0) Hle). }
  apply Qle_to_QleT'.
  apply (Qle_trans (qs k * Qinv (qs N)) (qs N * Qinv (qs N)) 1).
  - apply Qmult_le_compat_r.
    + apply QleT'_to_Qle. apply abl9_qs_mono. exact Hk.
    + apply Qlt_le_weak. apply Qinv_lt_0_compat. apply QltT_to_Qlt. exact Hz0.
  - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT.
    apply Qmult_inv_r. exact HzN0.
Defined.

(* ============================================================ *)
(* Convex combination bound: 0 <= l <= 1, |a| <= 1, |b| <= 1       *)
(*   imply |(1-l)*a + l*b| <= 1 (the arithmetic core of the path  *)
(*   domain certificate, via t_n + l*h_n as a convex combination  *)
(*   of t_n and t_n + h_n).                                       *)
(* ============================================================ *)
Lemma abl9_q_convex_abs : forall l a b : Q,
  QleT' 0 l -> QleT' l 1 -> QleT' (Qabs a) 1 -> QleT' (Qabs b) 1 ->
  QleT' (Qabs ((1 - l) * a + l * b)) 1.
Proof.
  intros l a b Hl0 Hl1 Ha Hb.
  assert (Hl0q : Qle 0 (1 - l)).
  { apply (Qle_trans 0 (1 + -1) (1 - l)).
    - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
    - apply Qplus_le_compat.
      + apply Qle_refl.
      + apply (Qopp_le_compat l 1). exact (QleT'_to_Qle _ _ Hl1). }
  assert (Hl1q : Qle l 1) by (exact (QleT'_to_Qle _ _ Hl1)).
  assert (Haq : Qle (Qabs a) 1) by (exact (QleT'_to_Qle _ _ Ha)).
  assert (Hbq : Qle (Qabs b) 1) by (exact (QleT'_to_Qle _ _ Hb)).
  apply Qle_to_QleT'.
  apply (Qle_trans (Qabs ((1 - l) * a + l * b))
                   (Qabs ((1 - l) * a) + Qabs (l * b)) 1).
  - apply Qabs_triangle.
  - apply (Qle_trans (Qabs ((1 - l) * a) + Qabs (l * b))
                     ((1 - l) * Qabs a + l * Qabs b) 1).
    + apply Qplus_le_compat.
      * apply (Qle_trans (Qabs ((1 - l) * a))
                         (Qabs (1 - l) * Qabs a) ((1 - l) * Qabs a)).
        -- apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT.
           apply Qabs_Qmult.
        -- apply (Qmult_le_compat_r (Qabs (1 - l)) (1 - l) (Qabs a)).
           ++ apply (Qle_trans (Qabs (1 - l)) (1 - l) (1 - l)).
              ** apply QleT'_to_Qle. apply abl9_Qabs_le_self. exact Hl0q.
              ** apply Qle_refl.
           ++ apply Qabs_nonneg.
      * apply (Qle_trans (Qabs (l * b)) (Qabs l * Qabs b) (l * Qabs b)).
        -- apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT.
           apply Qabs_Qmult.
        -- apply (Qmult_le_compat_r (Qabs l) l (Qabs b)).
           ++ apply (Qle_trans (Qabs l) l l).
              ** apply QleT'_to_Qle. apply abl9_Qabs_le_self.
                 exact (QleT'_to_Qle 0 l Hl0).
              ** apply Qle_refl.
           ++ apply Qabs_nonneg.
    + apply (Qle_trans ((1 - l) * Qabs a + l * Qabs b)
                       ((1 - l) * 1 + l * 1) 1).
      * apply Qplus_le_compat.
        -- apply (Qmult_le_compat_nonneg (1 - l) (1 - l) (Qabs a) 1).
           ++ split; [exact Hl0q | apply Qle_refl].
           ++ split; [apply Qabs_nonneg | exact Haq].
        -- apply (Qmult_le_compat_nonneg l l (Qabs b) 1).
           ++ split; [exact (QleT'_to_Qle 0 l Hl0) | apply Qle_refl].
           ++ split; [apply Qabs_nonneg | exact Hbq].
      * apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
Defined.

(* ============================================================ *)
(* Step shrinking: |(qs k / qs N) * t| <= 1/4 whenever k <= N and  *)
(*   |t| <= 1/4, since the ratio lies in [0,1].                   *)
(* ============================================================ *)
Lemma abl9_lam_h_bnd : forall (t : Q) (k N : nat),
  NatLe 1 N -> NatLe k N -> QleT' (Qabs t) (1 # 4) ->
  QleT' (Qabs ((qs k / qs N) * t)) (1 # 4).
Proof.
  intros t k N HN Hk Ht.
  assert (Hr0 : Qle 0 (qs k / qs N)%Q)
    by (apply QleT'_to_Qle; apply abl9_qs_ratio_lo; assumption).
  assert (Hr1 : Qle (qs k / qs N)%Q 1)
    by (apply QleT'_to_Qle; apply abl9_qs_ratio_hi; assumption).
  assert (Htq : Qle (Qabs t) (1 # 4)) by (exact (QleT'_to_Qle _ _ Ht)).
  apply Qle_to_QleT'.
  apply (Qle_trans (Qabs ((qs k / qs N) * t))
                   (Qabs (qs k / qs N) * Qabs t) (1 * (1 # 4))).
  - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. apply Qabs_Qmult.
  - apply Qmult_le_compat_nonneg.
    + split.
      * apply Qabs_nonneg.
      * apply (Qle_trans (Qabs (qs k / qs N)) (qs k / qs N) 1).
        -- apply QleT'_to_Qle. apply abl9_Qabs_le_self. exact Hr0.
        -- exact Hr1.
    + split.
      * apply Qabs_nonneg.
      * exact Htq.
Defined.

(* ============================================================ *)
(* Subdivision step scale: qs N * ((1/qs N) * t) == t for 0 < qs N *)
(*   (the Q point value behind the walk nodes).                   *)
(* ============================================================ *)
Lemma abl9_hN_step_scale : forall (N : nat) (t : Q),
  QltT 0 (qs N) -> QeqT (qs N * (((1 # 1) / qs N) * t)) t.
Proof.
  intros N t Hz.
  assert (Hzq : Qlt 0 (qs N)) by (apply QltT_to_Qlt; exact Hz).
  assert (HzN0 : ~ (qs N == 0)%Q).
  { intros H0. exact (Qlt_not_eq 0 (qs N) Hzq (Qeq_sym _ _ H0)). }
  apply qeq_imp_qeqT.
  assert (Hc : (qs N * ((1 # 1) / qs N)%Q == 1)%Q)
    by (unfold Qdiv; field; exact HzN0).
  rewrite Qmult_assoc. rewrite Hc. ring.
Defined.

(* ============================================================ *)
(* Walk node projection: the carrier of abl9_walk b s k is         *)
(*   b_n + qs k * s_n at every index (pointwise, decidable face). *)
(* ============================================================ *)
Lemma abl9_walk_proj : forall (b s : Real) (k n : nat),
  QeqT (projT1 (abl9_walk b s k) n) (projT1 b n + qs k * projT1 s n).
Proof.
  intros b s k. induction k as [| j IHj]; intros n.
  - cbn [abl9_walk qs]. apply qeq_imp_qeqT. ring.
  - cbn [abl9_walk qs]. apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (real_plus_proj (abl9_walk b s j) s n)).
    rewrite (qeqT_imp_qeq _ _ (IHj n)).
    ring.
Defined.

(* ============================================================ *)
(* Walk node domain: |walk x (h/qs N) k| <= 1 at every index       *)
(*   whenever |x| <= 1, |h| <= 1/4 and |x+h| <= 1 pointwise: the  *)
(*   node is the convex combination (1-l)*x + l*(x+h) with        *)
(*   l := qs k / qs N in [0,1].                                   *)
(* ============================================================ *)
Lemma abl9_walk_dom : forall (x h : Real) (N k : nat),
  NatLe 1 N -> NatLe k N ->
  (forall n : nat, QleT' (Qabs (projT1 x n)) 1) ->
  (forall n : nat, QleT' (Qabs (projT1 h n)) (1 # 4)) ->
  (forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1) ->
  forall n : nat,
  QleT' (Qabs (projT1 (abl9_walk x (abl9_hN_step h (qs N)) k) n)) 1.
Proof.
  intros x h N k HN Hk Hx Hh4 Hxh n.
  assert (Hr0 : QleT' 0 (qs k / qs N)%Q) by (apply abl9_qs_ratio_lo; assumption).
  assert (Hr1 : QleT' (qs k / qs N)%Q 1) by (apply abl9_qs_ratio_hi; assumption).
  assert (Ew : projT1 (abl9_walk x (abl9_hN_step h (qs N)) k) n
               == projT1 x n + (qs k / qs N) * projT1 h n).
  { rewrite (qeqT_imp_qeq _ _ (abl9_walk_proj x (abl9_hN_step h (qs N)) k n)).
    unfold abl9_hN_step.
    rewrite (qeqT_imp_qeq _ _
               (real_mult_proj (real_const ((1 # 1) / qs N)%Q) h n)).
    rewrite (qeqT_imp_qeq _ _ (real_const_proj ((1 # 1) / qs N)%Q n)).
    unfold Qdiv. ring. }
  assert (Hb : Qle (Qabs (projT1 (abl9_walk x (abl9_hN_step h (qs N)) k) n)) 1).
  { apply (Qle_trans (Qabs (projT1 (abl9_walk x (abl9_hN_step h (qs N)) k) n))
                     (Qabs ((1 - qs k / qs N) * projT1 x n
                            + (qs k / qs N) * projT1 (real_plus x h) n)) 1).
    - apply QleT'_to_Qle. apply qeq_imp_qle.
      apply abl9_Qabs_wd.
      rewrite Ew. rewrite (qeqT_imp_qeq _ _ (real_plus_proj x h n)). ring.
    - apply QleT'_to_Qle. apply (abl9_q_convex_abs (qs k / qs N)%Q).
      + exact Hr0.
      + exact Hr1.
      + exact (Hx n).
      + exact (Hxh n). }
  apply Qle_to_QleT'. exact Hb.
Defined.

(* ============================================================ *)
(* Zero-witness positivity tool: the transparent witness carrier    *)
(*   with fixed rate eps := 1/2 and fixed index N := 0, plus its   *)
(*   projection law: below the rate-0 index the reciprocal value   *)
(*   computes to Qinv of the point carrier.                        *)
(* ============================================================ *)
Definition abl9_poswit (D : Real)
  (H : forall n : nat, QltT (1 # 2)%Q (projT1 D n - projT1 real_zero n)) :
  real_lt real_zero D.
Proof.
  unfold real_lt.
  exists (1 # 2)%Q. split.
  - apply Qlt_to_QltT. reflexivity.
  - exists 0%nat. intros n _. apply H.
Defined.

Lemma abl9_poswit_proj : forall (D : Real)
  (H : forall n : nat, QltT (1 # 2)%Q (projT1 D n - projT1 real_zero n))
  (n : nat),
  QeqT (projT1 (real_inv_pos D (abl9_poswit D H)) n) (Qinv (projT1 D n)).
Proof.
  intros D H n.
  destruct D as [u Hu].
  apply qeq_imp_qeqT.
  cbn [projT1 real_inv_pos Nat.leb abl9_poswit].
  reflexivity.
Defined.

(* ============================================================ *)
(* Main positivity face: 1/2 < 1 + (x+h)*x - 0 pointwise, from     *)
(*   the denominator bound 3/4 <= 1+(x+t)*x for |x| <= 1,         *)
(*   |t| <= 1/4.                                                  *)
(* ============================================================ *)
Lemma abl9_posmain_pt : forall (x h : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hh4 : forall n : nat, QleT' (Qabs (projT1 h n)) (1 # 4)) (n : nat),
  QltT (1 # 2)%Q
    (projT1 (real_plus real_one (real_mult (real_plus x h) x)) n
     - projT1 real_zero n).
Proof.
  intros x h Hx Hh4 n.
  apply (abl9_Qlt_transfer_r (1 # 2)%Q
           (1 + (projT1 x n + projT1 h n) * projT1 x n - 0)%Q
           (projT1 (real_plus real_one (real_mult (real_plus x h) x)) n
            - projT1 real_zero n)).
  - rewrite (qeqT_imp_qeq _ _
               (real_plus_proj real_one (real_mult (real_plus x h) x) n)).
    rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
    rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus x h) x n)).
    rewrite (qeqT_imp_qeq _ _ (real_plus_proj x h n)).
    cbn [projT1 real_zero].
    ring.
  - apply (Qlt_le_trans (1 # 2) (3 # 4)
             (1 + (projT1 x n + projT1 h n) * projT1 x n - 0)).
    + unfold Qlt. simpl. lia.
    + apply (Qle_trans (3 # 4)
               (1 + (projT1 x n + projT1 h n) * projT1 x n)
               (1 + (projT1 x n + projT1 h n) * projT1 x n - 0)).
      * apply QleT'_to_Qle. apply abl9_q_path_den.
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
(* Walk node positivity face: 1/2 < 1 + (walk k)*x - 0 pointwise,  *)
(*   from the same denominator bound at the pair (x_n, l*h_n)     *)
(*   with the shrunk step |l*h_n| <= 1/4.                         *)
(* ============================================================ *)
Lemma abl9_walkpos_pt : forall (x h : Real) (N k : nat),
  NatLe 1 N -> NatLe k N ->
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
    rewrite (qeqT_imp_qeq _ _
               (real_mult_proj (real_const ((1 # 1) / qs N)%Q) h n)).
    rewrite (qeqT_imp_qeq _ _ (real_const_proj ((1 # 1) / qs N)%Q n)).
    unfold Qdiv. ring. }
  apply (abl9_Qlt_transfer_r (1 # 2)%Q
           (1 + (projT1 x n + (qs k / qs N) * projT1 h n) * projT1 x n - 0)%Q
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
    ring.
  - apply (Qlt_le_trans (1 # 2) (3 # 4)
             (1 + (projT1 x n + (qs k / qs N) * projT1 h n) * projT1 x n - 0)).
    + unfold Qlt. simpl. lia.
    + apply (Qle_trans (3 # 4)
               (1 + (projT1 x n + (qs k / qs N) * projT1 h n) * projT1 x n)
               (1 + (projT1 x n + (qs k / qs N) * projT1 h n) * projT1 x n - 0)).
      * apply QleT'_to_Qle. apply abl9_q_path_den.
        -- exact (QleT'_to_Qle _ _ (Hx n)).
        -- apply QleT'_to_Qle. apply abl9_lam_h_bnd.
           ++ exact HN.
           ++ exact Hk.
           ++ exact (Hh4 n).
      * apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
Defined.

Definition abl9_walk_pos (x h : Real) (N k : nat)
  (HN : NatLe 1 N) (Hk : NatLe k N)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hh4 : forall n : nat, QleT' (Qabs (projT1 h n)) (1 # 4)) :
  real_lt real_zero
    (real_plus real_one (real_mult (abl9_walk x (abl9_hN_step h (qs N)) k) x)) :=
  abl9_poswit
    (real_plus real_one (real_mult (abl9_walk x (abl9_hN_step h (qs N)) k) x))
    (abl9_walkpos_pt x h N k HN Hk Hx Hh4).

(* ============================================================ *)
(* The two reciprocal projection laws (specializations of          *)
(*   abl9_poswit_proj at the main and walk positivity carriers,   *)
(*   so assembly sites never unfold the witness).                 *)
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
  (HN : NatLe 1 N) (Hk : NatLe k N)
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
(* Path domain at walk nodes: |w(walk k, x)| <= 1 at every index,  *)
(*   by the landed path bound with f == (x_n + l*h_n) - x_n =     *)
(*   l*h_n at the pair (x_n, l*h_n).                              *)
(* ============================================================ *)
Lemma abl9_wwalk_dom : forall (x h : Real) (N k : nat)
  (HN : NatLe 1 N) (Hk : NatLe k N)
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
    rewrite (qeqT_imp_qeq _ _
               (real_mult_proj (real_const ((1 # 1) / qs N)%Q) h n)).
    rewrite (qeqT_imp_qeq _ _ (real_const_proj ((1 # 1) / qs N)%Q n)).
    unfold Qdiv. ring. }
  assert (Ec : projT1
    (abl9_brg_w_real (abl9_walk x (abl9_hN_step h (qs N)) k) x
                     (abl9_walk_pos x h N k HN Hk Hx Hh4)) n
    == (projT1 x n + (qs k / qs N) * projT1 h n + - projT1 x n)
       * Qinv (1 + (projT1 x n + (qs k / qs N) * projT1 h n) * projT1 x n)).
  { unfold abl9_brg_w_real.
    rewrite (qeqT_imp_qeq _ _
               (real_mult_proj
                  (real_plus (abl9_walk x (abl9_hN_step h (qs N)) k)
                             (real_opp x))
                  (real_inv_pos
                     (real_plus real_one
                        (real_mult (abl9_walk x (abl9_hN_step h (qs N)) k) x))
                     (abl9_walk_pos x h N k HN Hk Hx Hh4)) n)).
    rewrite (qeqT_imp_qeq _ _
               (real_plus_proj (abl9_walk x (abl9_hN_step h (qs N)) k)
                  (real_opp x) n)).
    rewrite (qeqT_imp_qeq _ _ (real_opp_proj x n)).
    rewrite (qeqT_imp_qeq _ _
               (abl9_walkpos_proj x h N k HN Hk Hx Hh4 n)).
    rewrite (qeqT_imp_qeq _ _
               (real_plus_proj real_one
                  (real_mult (abl9_walk x (abl9_hN_step h (qs N)) k) x) n)).
    rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
    rewrite (qeqT_imp_qeq _ _
               (real_mult_proj (abl9_walk x (abl9_hN_step h (qs N)) k) x n)).
    rewrite Ew.
    ring. }
  apply Qle_to_QleT'.
  apply (Qle_trans (Qabs (projT1
           (abl9_brg_w_real (abl9_walk x (abl9_hN_step h (qs N)) k) x
                            (abl9_walk_pos x h N k HN Hk Hx Hh4)) n))
                   (Qabs ((projT1 x n + (qs k / qs N) * projT1 h n
                           + - projT1 x n)
                          * Qinv (1 + (projT1 x n + (qs k / qs N)
                                       * projT1 h n) * projT1 x n)))
                   1).
  - apply QleT'_to_Qle. apply qeq_imp_qle. apply abl9_Qabs_wd. exact Ec.
  - apply QleT'_to_Qle.
    apply (abl9_wpath_pt_bnd
             (projT1 x n + (qs k / qs N) * projT1 h n + - projT1 x n)
             (projT1 x n) ((qs k / qs N) * projT1 h n)
             (projT1 x n) ((qs k / qs N) * projT1 h n)).
    + exact (Hx n).
    + apply abl9_lam_h_bnd.
      * exact HN.
      * exact Hk.
      * exact (Hh4 n).
    + exact (Hx n).
    + apply abl9_lam_h_bnd.
      * exact HN.
      * exact Hk.
      * exact (Hh4 n).
    + apply qeq_imp_qeqT. ring.
Defined.

(* ============================================================ *)
(* The per-node quantity: phi_k := A(t_k) - A(x) - A(w(t_k,x)),    *)
(*   A the Cauchy arctan value; each node carries its own domain  *)
(*   and positivity certificates.                                 *)
(* ============================================================ *)
Definition abl9_phi_at (x h : Real) (N : nat)
  (HN : NatLe 1 N)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hh4 : forall n : nat, QleT' (Qabs (projT1 h n)) (1 # 4))
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1)
  (k : nat) (Hk : NatLe k N) : Real :=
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
(* Endpoint: A(x) - A(x) - A(w(x,x)) == 0, since w(x,x) has zero   *)
(*   numerator ((x_n - x_n) * inv(...)), so its arctan value is    *)
(*   the arctan of zero.                                          *)
(* ============================================================ *)
Lemma abl9_asem_endpoint : forall (x h : Real) (N : nat)
  (HN : NatLe 1 N)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hh4 : forall n : nat, QleT' (Qabs (projT1 h n)) (1 # 4))
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1)
  (Hk0 : NatLe 0 N),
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
        rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_mult x x) n)).
        rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
        rewrite (qeqT_imp_qeq _ _ (real_mult_proj x x n)).
        cbn [projT1].
        ring.
  - apply real_eq_of_zero_diff. intros n. apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _
               (real_plus_proj real_zero (real_opp real_zero) n)).
    rewrite (qeqT_imp_qeq _ _ (real_opp_proj real_zero n)).
    cbn [projT1 real_zero].
    ring.
Defined.

(* ============================================================ *)
(* Rearrangement: (U - V - W == 0) implies (U - V == W), purely    *)
(*   from the real_eq additive laws.                              *)
(* ============================================================ *)
Lemma abl9_asem_move : forall U V W : Real,
  real_eq (real_plus (real_plus U (real_opp V)) (real_opp W)) real_zero ->
  real_eq (real_plus U (real_opp V)) W.
Proof.
  intros U V W H.
  assert (Hneg : real_eq (real_plus (real_opp W) W) real_zero).
  { apply (real_eq_trans (real_plus (real_opp W) W)
             (real_plus W (real_opp W)) real_zero).
    - apply real_eq_of_zero_diff. intros n. apply qeq_imp_qeqT.
      rewrite (qeqT_imp_qeq _ _ (real_plus_proj (real_opp W) W n)).
      rewrite (qeqT_imp_qeq _ _ (real_plus_proj W (real_opp W) n)).
      rewrite (qeqT_imp_qeq _ _ (real_opp_proj W n)).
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
      * apply real_eq_of_zero_diff. intros n. apply qeq_imp_qeqT.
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
        ring.
      * apply (real_eq_trans
                 (real_plus (real_plus (real_plus U (real_opp V)) (real_opp W)) W)
                 (real_plus real_zero W) W).
        -- apply (RealSetoid.real_eq_plus_compat
                     (real_plus (real_plus U (real_opp V)) (real_opp W)) W
                     real_zero W).
           ++ exact H.
           ++ apply real_eq_refl.
        -- apply real_eq_of_zero_diff. intros n. apply qeq_imp_qeqT.
           rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_zero W n)).
           cbn [projT1 real_zero].
           ring.
Defined.

(* ============================================================ *)
(* Main assembled theorem: under the pointwise domain faces and a  *)
(*   one-step real_eq premise along the node family, the endpoint *)
(*   increment A(x+h) - A(x) equals the arctan value at the path  *)
(*   quotient w(x+h,x).                                           *)
(* ============================================================ *)
Lemma abl9_atan_diff_formula_asem : forall (x h : Real) (N : nat)
  (HN : NatLe 1 N)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hh4 : forall n : nat, QleT' (Qabs (projT1 h n)) (1 # 4))
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1),
  (forall (i : nat) (Hi : NatLe (Datatypes.S i) N),
     real_eq (abl9_phi_at x h N HN Hx Hh4 Hxh (Datatypes.S i) Hi)
             (abl9_phi_at x h N HN Hx Hh4 Hxh i
                (NatLe_lift i N (Nat.le_trans i (Datatypes.S i) N
                               (Nat.le_succ_diag_r i)
                               (NatLe_drop_le (Datatypes.S i) N Hi))))) ->
  real_eq (real_plus (cauchy_real_arctan (real_plus x h) Hxh)
                     (real_opp (cauchy_real_arctan x Hx)))
          (cauchy_real_arctan
             (abl9_brg_w_real (real_plus x h) x
                (abl9_asem_pos_main x h Hx Hh4))
             (abl9_brg_wpath_dom x h
                (abl9_asem_pos_main x h Hx Hh4) Hx Hh4)).
Proof.
  intros x h N HN Hx Hh4 Hxh Hstep.
  assert (HzN0 : ~ (qs N == 0)%Q).
  { intros H0.
    assert (Hlt : Qlt 0 (qs N))
      by (apply QltT_to_Qlt; apply abl9_qs_pos; exact HN).
    assert (Hle : Qle (qs N) 0)
      by (apply QleT'_to_Qle; apply qeq_imp_qle; apply qeq_imp_qeqT; exact H0).
    exact (Qlt_not_le 0 (qs N) Hlt Hle). }
  assert (Hscale : forall t : Q,
    (qs N * (((1 # 1) / qs N) * t) == t)%Q)
    by (intros t; apply qeqT_imp_qeq; apply abl9_hN_step_scale;
        apply abl9_qs_pos; exact HN).
  assert (Hk0 : NatLe 0 N) by (apply NatLe_lift; apply Nat.le_0_l).
  (* Indexed telescoping along the node family; base is the regular *)
  (* endpoint form at k = 0.                                        *)
  assert (Htel : forall (k : nat) (Hk : NatLe k N),
    real_eq (abl9_phi_at x h N HN Hx Hh4 Hxh k Hk)
            (real_plus
               (real_plus (cauchy_real_arctan x Hx)
                          (real_opp (cauchy_real_arctan x Hx)))
               (real_opp
                  (cauchy_real_arctan
                     (abl9_brg_w_real x x
                        (abl9_walk_pos x h N 0%nat HN Hk0 Hx Hh4))
                     (abl9_wwalk_dom x h N 0%nat HN Hk0 Hx Hh4))))).
  { intros k. induction k as [| j IHj]; intro Hk.
    - apply (real_eq_trans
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
          rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_mult x x) n)).
          rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
          rewrite (qeqT_imp_qeq _ _ (real_mult_proj x x n)).
          cbn [projT1].
          ring.
    - apply (real_eq_trans
               (abl9_phi_at x h N HN Hx Hh4 Hxh (Datatypes.S j) Hk)
               (abl9_phi_at x h N HN Hx Hh4 Hxh j
                  (NatLe_lift j N (Nat.le_trans j (Datatypes.S j) N
                                 (Nat.le_succ_diag_r j)
                                 (NatLe_drop_le (Datatypes.S j) N Hk))))
               (real_plus
                  (real_plus (cauchy_real_arctan x Hx)
                             (real_opp (cauchy_real_arctan x Hx)))
                  (real_opp
                     (cauchy_real_arctan
                        (abl9_brg_w_real x x
                           (abl9_walk_pos x h N 0%nat HN Hk0 Hx Hh4))
                        (abl9_wwalk_dom x h N 0%nat HN Hk0 Hx Hh4))))).
      + exact (Hstep j Hk).
      + exact (IHj (NatLe_lift j N (Nat.le_trans j (Datatypes.S j) N
                                 (Nat.le_succ_diag_r j)
                                 (NatLe_drop_le (Datatypes.S j) N Hk)))). }
  assert (HTop : real_eq (abl9_phi_at x h N HN Hx Hh4 Hxh N (NatLe_refl N))
                         (real_plus
                            (real_plus (cauchy_real_arctan x Hx)
                                       (real_opp (cauchy_real_arctan x Hx)))
                            (real_opp
                               (cauchy_real_arctan
                                  (abl9_brg_w_real x x
                                     (abl9_walk_pos x h N 0%nat HN Hk0 Hx Hh4))
                                  (abl9_wwalk_dom x h N 0%nat HN Hk0 Hx Hh4)))))
    by (apply Htel; apply NatLe_refl).
  (* Node-to-target transfer: phi_N equals the target pair with the  *)
  (* main-form path quotient (the walk at N is x + h, and w at that  *)
  (* node is the main-form quotient, pointwise).                     *)
  assert (Htr : real_eq (abl9_phi_at x h N HN Hx Hh4 Hxh N (NatLe_refl N))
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
                   (abl9_walk_dom x h N N HN (NatLe_refl N) Hx Hh4 Hxh))
                (real_opp (cauchy_real_arctan x Hx)))
             (real_opp
                (cauchy_real_arctan
                   (abl9_brg_w_real (abl9_walk x (abl9_hN_step h (qs N)) N) x
                      (abl9_walk_pos x h N N HN (NatLe_refl N) Hx Hh4))
                   (abl9_wwalk_dom x h N N HN (NatLe_refl N) Hx Hh4)))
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
                  (abl9_walk_dom x h N N HN (NatLe_refl N) Hx Hh4 Hxh))
               (real_opp (cauchy_real_arctan x Hx))
               (cauchy_real_arctan (real_plus x h) Hxh)
               (real_opp (cauchy_real_arctan x Hx))).
      + apply (abl9_arctan_wd_real
                 (abl9_walk x (abl9_hN_step h (qs N)) N) (real_plus x h)
                 (abl9_walk_dom x h N N HN (NatLe_refl N) Hx Hh4 Hxh) Hxh).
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
        * symmetry. exact (qeqT_imp_qeq _ _ (real_plus_proj x h n)).
      + apply real_eq_refl.
    - apply (RealSetoid.real_eq_opp_compat
               (cauchy_real_arctan
                  (abl9_brg_w_real (abl9_walk x (abl9_hN_step h (qs N)) N) x
                     (abl9_walk_pos x h N N HN (NatLe_refl N) Hx Hh4))
                  (abl9_wwalk_dom x h N N HN (NatLe_refl N) Hx Hh4))
               (cauchy_real_arctan
                  (abl9_brg_w_real (real_plus x h) x
                     (abl9_asem_pos_main x h Hx Hh4))
                  (abl9_brg_wpath_dom x h
                     (abl9_asem_pos_main x h Hx Hh4) Hx Hh4))).
      + apply (abl9_arctan_wd_real
                 (abl9_brg_w_real (abl9_walk x (abl9_hN_step h (qs N)) N) x
                    (abl9_walk_pos x h N N HN (NatLe_refl N) Hx Hh4))
                 (abl9_brg_w_real (real_plus x h) x
                    (abl9_asem_pos_main x h Hx Hh4))
                 (abl9_wwalk_dom x h N N HN (NatLe_refl N) Hx Hh4)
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
                         (abl9_walk_pos x h N N HN (NatLe_refl N) Hx Hh4)) n)).
        rewrite (qeqT_imp_qeq _ _
                   (real_plus_proj (abl9_walk x (abl9_hN_step h (qs N)) N)
                      (real_opp x) n)).
        rewrite (qeqT_imp_qeq _ _ (real_opp_proj x n)).
        rewrite (qeqT_imp_qeq _ _
                   (abl9_walkpos_proj x h N N HN (NatLe_refl N) Hx Hh4 n)).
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
  (* Closure: target pair == 0, then rearrangement.                  *)
  assert (Hfin : real_eq
    (real_plus
       (real_plus (cauchy_real_arctan (real_plus x h) Hxh)
                  (real_opp (cauchy_real_arctan x Hx)))
       (real_opp
          (cauchy_real_arctan
             (abl9_brg_w_real (real_plus x h) x
                (abl9_asem_pos_main x h Hx Hh4))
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
             (abl9_phi_at x h N HN Hx Hh4 Hxh N (NatLe_refl N))).
    - apply real_eq_sym. exact Htr.
    - apply (real_eq_trans
               (abl9_phi_at x h N HN Hx Hh4 Hxh N (NatLe_refl N))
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
(* Domain of the inverse form: |inv(1+(x+h)*x) * h| <= 1 at every  *)
(*   index, by the landed path bound with f == h_n.               *)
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
  assert (Hpair : Qle (Qabs (Qinv (1 + (projT1 x n + projT1 h n) * projT1 x n)
                             * projT1 h n)) 1).
  { apply (Qle_trans (Qabs (Qinv (1 + (projT1 x n + projT1 h n) * projT1 x n)
                             * projT1 h n))
                     (Qabs (projT1 h n
                               * Qinv (1 + (projT1 x n + projT1 h n)
                                       * projT1 x n)))
                     1).
    - apply QleT'_to_Qle. apply qeq_imp_qle. apply abl9_Qabs_wd. apply Qmult_comm.
    - apply QleT'_to_Qle.
      apply (abl9_wpath_pt_bnd (projT1 h n) (projT1 x n) (projT1 h n)
               (projT1 x n) (projT1 h n)).
      + exact (Hx n).
      + exact (Hh4 n).
      + exact (Hx n).
      + exact (Hh4 n).
      + apply qeq_imp_qeqT. ring. }
  apply Qle_to_QleT'.
  apply (Qle_trans (Qabs (projT1
           (real_mult (real_inv_pos (real_plus real_one
                        (real_mult (real_plus x h) x))
                       (abl9_asem_pos_main x h Hx Hh4)) h) n))
                   (Qabs (Qinv (1 + (projT1 x n + projT1 h n) * projT1 x n)
                          * projT1 h n))
                   1).
  - apply QleT'_to_Qle. apply qeq_imp_qle. apply abl9_Qabs_wd. exact Eproj.
  - exact Hpair.
Defined.

(* ============================================================ *)
(* Inverse-form theorem: under the same faces, the endpoint        *)
(*   increment equals the arctan value at inv(1+(x+h)*x) * h,     *)
(*   composing the assembled theorem with the pointwise alignment *)
(*   of the path quotient with the inverse form.                  *)
(* ============================================================ *)
Lemma abl9_atan_diff_formula_inv : forall (x h : Real) (N : nat)
  (HN : NatLe 1 N)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hh4 : forall n : nat, QleT' (Qabs (projT1 h n)) (1 # 4))
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1),
  (forall (i : nat) (Hi : NatLe (Datatypes.S i) N),
     real_eq (abl9_phi_at x h N HN Hx Hh4 Hxh (Datatypes.S i) Hi)
             (abl9_phi_at x h N HN Hx Hh4 Hxh i
                (NatLe_lift i N (Nat.le_trans i (Datatypes.S i) N
                               (Nat.le_succ_diag_r i)
                               (NatLe_drop_le (Datatypes.S i) N Hi))))) ->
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
              (abl9_brg_w_real (real_plus x h) x
                 (abl9_asem_pos_main x h Hx Hh4))
              (abl9_brg_wpath_dom x h
                 (abl9_asem_pos_main x h Hx Hh4) Hx Hh4))
           (cauchy_real_arctan
              (real_mult (real_inv_pos (real_plus real_one
                           (real_mult (real_plus x h) x))
                              (abl9_asem_pos_main x h Hx Hh4)) h)
              (abl9_invform_dom x h Hx Hh4 Hxh))).
  - exact (abl9_atan_diff_formula_asem x h N HN Hx Hh4 Hxh Hstep).
  - apply (abl9_arctan_wd_real
             (abl9_brg_w_real (real_plus x h) x
                (abl9_asem_pos_main x h Hx Hh4))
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
    rewrite (qeqT_imp_qeq _ _ (real_plus_proj (real_plus x h) (real_opp x) n)).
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
(* Assumption audit: one Print Assumptions per lemma of this       *)
(* module.                                                        *)
(* ============================================================ *)
Print Assumptions abl9_qs_mono.
Print Assumptions abl9_qs_ratio_lo.
Print Assumptions abl9_qs_ratio_hi.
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

(* Extraction spot-check of the two conclusion faces. *)
Recursive Extraction abl9_atan_diff_formula_asem.
Recursive Extraction abl9_atan_diff_formula_inv.
