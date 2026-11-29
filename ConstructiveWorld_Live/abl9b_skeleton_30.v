(* ========================================================================== *)
(* Mission. Local sensitivity of arctan on the unit band of Cauchy real     *)
(*            sequences: given x with |x_n| <= 1 pointwise and a difference *)
(*            formula (arctan(x+h) - arctan(x) equals arctan of the clamped *)
(*            weight w~ = min(max(h/(1+(x+h)x), -1), 1) in the real_eq      *)
(*            tail sense), produce delta := min(min(1/4, d8/2), eps/16) > 0 *)
(*            so that |h| < delta moves arctan by at most eps*|h| + eps';   *)
(*            certificates: 0 < 1+(x+h)x, |w| <= (4/3)|h| <= 1/3, |w~|<=1. *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp,               *)
(*            S07_RealSetoidExpLog, S08_RealMainlineDPO, S09_EntropyReal,   *)
(*            S11_TP3B5, abl_arctan_smallincr_15, abl_arctan_diff_16;       *)
(*            Stdlib QArith, Qabs, Qminmax, Arith, Setoid, Lia, Lqa.       *)
(* References. Stdlib Qabs (Qabs_Qle_condition, Qabs_Qlt_condition,        *)
(*            Qabs_Qmult) and Qminmax (Q.min_glb, Q.le_max_r, Q.le_min_r);  *)
(*            S11 supply: b5n_xinv_le, b5i_abs_le_pointwise, cauchy_real_arctan. *)
(* Constructivity. Every statement face is Set-carried: predicates are the *)
(*            decidable QltT/QleT'/QeqT forms (Id of boolean comparison),  *)
(*            real order/equality via S02 Set definitions real_lt,         *)
(*            real_le, real_eq, conjunctions the S01 Set product And,      *)
(*            tails sigT; no Prop component sits in any carrier, so the    *)
(*            conclusions stay extractable.  Prop reasoning (Qle/Qlt       *)
(*            chains, nra from Stdlib Lqa over Q) is confined to proof     *)
(*            bodies, which stays constructive; every item ends in Defined *)
(*            (transparent), nothing is closed opaquely (the pure-Prop     *)
(*            bridge policy is vacuous); zero external assumptions, zero   *)
(*            classical steps.                                            *)
(* Build. rocq c -native-compiler no -q -Q <Set world root> ""            *)
(*            abl9b_skeleton_30.v (single shot; dependencies resolve from  *)
(*            the ConstructiveWorld-Set live tree).                        *)
(* ========================================================================== *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import S09_EntropyReal.
Require Import S11_TP3B5.
Require Import abl_arctan_smallincr_15.
Require Import abl_arctan_diff_16.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qminmax
               Arith.Arith Setoid Morphisms Lia Lqa.

(* ============================================================ *)
(* Q-layer bridges: two-sided absolute value bounds and the      *)
(* cross-multiplication core, all stated over the decidable      *)
(* Set faces (QleT'/QltT) with Prop reasoning inside proofs.     *)
(* ============================================================ *)

Lemma abl9b_q_dom34 : forall (xn hn : Q),
  QleT' (Qabs xn) 1 -> QltT (Qabs hn) (1#4) -> QleT' (3#4) (1 + (xn + hn) * xn).
Proof.
  intros xn hn Hx Hh.
  apply Qle_to_QleT'.
  apply QleT'_to_Qle in Hx.
  apply QltT_to_Qlt in Hh.
  apply Qabs_Qle_condition in Hx.
  apply Qabs_Qlt_condition in Hh.
  assert (Hs : Qle 0 (xn * xn)) by (apply QleT'_to_Qle; apply Qsquare_nonneg).
  nra.
Defined.

Lemma abl9b_q_dom_T : forall (xn hn : Q),
  QleT' (Qabs xn) 1 -> QltT (Qabs hn) (1#4) -> QltT (1#4) (1 + (xn + hn) * xn).
Proof.
  intros xn hn Hx Hh.
  apply Qlt_to_QltT.
  apply (Qlt_le_trans (1#4) (3#4) (1 + (xn + hn) * xn)).
  - unfold Qlt; simpl; lia.
  - apply QleT'_to_Qle. apply abl9b_q_dom34; assumption.
Defined.

Lemma abl9b_q_wbnd : forall (hn D : Q),
  QleT' (3#4) D -> QltT (Qabs hn) (1#4) ->
  And (QleT' (Qabs (hn * Qinv D)) (Qmult (4#3) (Qabs hn)))
      (QleT' (Qabs (hn * Qinv D)) (1#3)).
Proof.
  intros hn D HD Hh.
  assert (Ha0 : Qle 0 (Qabs hn)) by apply Qabs_nonneg.
  assert (HDpos : Qlt 0 D).
  { apply (Qlt_le_trans 0 (3#4) D); [unfold Qlt; simpl; lia | apply QleT'_to_Qle; exact HD]. }
  assert (H34 : Qlt 0 (3#4)) by (unfold Qlt; simpl; lia).
  assert (HDinv0 : Qlt 0 (Qinv D)) by (apply Qinv_lt_0_compat; exact HDpos).
  assert (Hinv1 : QleT' (1 * Qinv D) (Qinv (3#4))).
  { apply (b5n_xinv_le 1 D (3#4)).
    - exact HDpos.
    - exact H34.
    - rewrite (Qmult_1_l (3#4)). apply QleT'_to_Qle. exact HD. }
  assert (Hinv : QleT' (Qinv D) (4#3)).
  { apply (qleT'_trans (Qinv D) (1 * Qinv D) (4#3)).
    - apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
    - apply (qleT'_trans (1 * Qinv D) (Qinv (3#4)) (4#3)).
      + exact Hinv1.
      + apply qeq_imp_qle. apply qeq_imp_qeqT. reflexivity. }
  assert (Habs : Qabs (hn * Qinv D) == Qabs hn * Qinv D).
  { rewrite Qabs_Qmult.
    rewrite (Qabs_pos (Qinv D) (Qlt_le_weak 0 (Qinv D) HDinv0)).
    reflexivity. }
  split.
  - apply Qle_to_QleT'. rewrite Habs.
    rewrite (Qmult_comm (Qabs hn) (Qinv D)).
    apply (Qmult_le_compat_r (Qinv D) (4#3) (Qabs hn)).
    + apply QleT'_to_Qle. exact Hinv.
    + exact Ha0.
  - apply Qle_to_QleT'. rewrite Habs.
    rewrite (Qmult_comm (Qabs hn) (Qinv D)).
    apply (Qle_trans _ (Qmult (4#3) (Qabs hn))).
    + apply (Qmult_le_compat_r (Qinv D) (4#3) (Qabs hn)).
      * apply QleT'_to_Qle. exact Hinv.
      * exact Ha0.
    + rewrite (Qmult_comm (4#3) (Qabs hn)).
      apply (Qle_trans _ (Qmult (1#4) (4#3))).
      * apply (Qmult_le_compat_r (Qabs hn) (1#4) (4#3)).
        -- apply Qlt_le_weak. apply QltT_to_Qlt. exact Hh.
        -- unfold Qle; simpl; lia.
      * unfold Qle; simpl; lia.
Defined.

Lemma abl9b_q_clamp_bnd : forall (a : Q), QleT' (Qabs (Qmin (Qmax a (-1)) 1)) 1.
Proof.
  intros a.
  apply Qle_to_QleT'.
  apply Qabs_Qle_condition. split.
  - apply Q.min_glb.
    + apply Q.le_max_r.
    + unfold Qle. simpl. lia.
  - apply Q.le_min_r.
Defined.

Lemma abl9b_q_clamp_id : forall (a : Q),
  QleT' (-1) a -> QleT' a 1 -> QeqT (Qmin (Qmax a (-1)) 1) a.
Proof.
  intros a H1 H2.
  apply qeq_imp_qeqT.
  rewrite (Q.max_l a (-1) (QleT'_to_Qle _ _ H1)).
  apply Q.min_l. exact (QleT'_to_Qle _ _ H2).
Defined.

(* ============================================================ *)
(* Domain certificate: |h| < 1/4 on the tail, pointwise.         *)
(* ============================================================ *)

Lemma abl9b_h_abs_tail : forall (h : Real),
  real_lt (real_abs h) (real_const (1 # 4)) ->
  sigT (fun N : nat => forall n : nat, NatLe N n ->
    QltT (Qabs (projT1 h n)) (1 # 4)).
Proof.
  intros h Hh4.
  destruct Hh4 as [e4 [He4T [N4 HN4]]].
  exists N4. intros n Hn.
  assert (Hlt : QltT e4 (Qminus (1#4) (Qabs (projT1 h n)))).
  { apply (qltT_eq_compat_r (Qminus (1#4) (Qabs (projT1 h n)))
                            (Qminus (projT1 (real_const (1#4)) n)
                                    (projT1 (real_abs h) n)) e4).
    - apply qeq_imp_qeqT.
      setoid_rewrite (qeqT_imp_qeq _ _ (real_const_proj (1#4) n)).
      setoid_rewrite (qeqT_imp_qeq _ _ (real_abs_proj h n)).
      reflexivity.
    - exact (HN4 n Hn). }
  apply QltT_to_Qlt in Hlt.
  assert (He40 : Qlt 0 e4) by (apply QltT_to_Qlt; exact He4T).
  apply Qlt_to_QltT.
  nra.
Defined.

(* Domain bound 0 < 1+(x+h)x, witness 1/4. *)
Lemma abl9b_dom_pos : forall (x h : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hh4 : real_lt (real_abs h) (real_const (1 # 4))),
  real_lt real_zero (real_plus real_one (real_mult (real_plus x h) x)).
Proof.
  intros x h Hx Hh4.
  destruct (abl9b_h_abs_tail h Hh4) as [N4 HN4].
  unfold real_lt.
  exists (1 # 4)%Q.
  split.
  - apply Qlt_to_QltT. unfold Qlt. simpl. lia.
  - exists N4.
    intros n Hn.
    assert (Hxa : Qle (Qabs (projT1 x n)) 1) by (apply QleT'_to_Qle; apply Hx).
    assert (Hq : projT1 (real_plus real_one (real_mult (real_plus x h) x)) n
                 - projT1 real_zero n
                 == 1 + ((projT1 x n + projT1 h n) * projT1 x n)).
    { setoid_rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_mult (real_plus x h) x) n)).
      setoid_rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus x h) x n)).
      setoid_rewrite (qeqT_imp_qeq _ _ (real_plus_proj x h n)).
      cbn [projT1 real_one real_zero].
      ring. }
    apply (b5a_QltT_eq_r (1#4) _ _ Hq).
    apply abl9b_q_dom_T.
    + exact (Hx n).
    + exact (HN4 n Hn).
Defined.

(* ============================================================ *)
(* Weight w := h/(1+(x+h)x) and its tail bounds; the clamped     *)
(* representative w~ := min(max(w,-1),1) with its global bound.  *)
(* ============================================================ *)

Definition abl9b_w (x h : Real)
  (Hd : real_lt real_zero (real_plus real_one (real_mult (real_plus x h) x))) : Real :=
  real_mult h (real_inv_pos (real_plus real_one (real_mult (real_plus x h) x)) Hd).

Lemma abl9b_w_bounds : forall (x h : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hh4 : real_lt (real_abs h) (real_const (1 # 4)))
  (Hd : real_lt real_zero (real_plus real_one (real_mult (real_plus x h) x))),
  sigT (fun N : nat => forall n : nat, NatLe N n ->
    And (QleT' (Qabs (projT1 (abl9b_w x h Hd) n)) (Qmult (4#3) (Qabs (projT1 h n))))
        (QleT' (Qabs (projT1 (abl9b_w x h Hd) n)) (1#3))).
Proof.
  intros x h Hx Hh4 Hd.
  destruct (abl9b_h_abs_tail h Hh4) as [N4 HN4].
  destruct (real_inv_proj (real_plus real_one (real_mult (real_plus x h) x)) Hd)
    as [Ninv HNinv].
  exists (Nat.max N4 Ninv).
  intros n Hn.
  apply NatLe_drop in Hn.
  assert (Hn4 : NatLe N4 n) by (apply NatLe_lift; lia).
  assert (Hninv : (Ninv <= n)%nat) by lia.
  assert (HDproj : projT1 (real_plus real_one (real_mult (real_plus x h) x)) n
                   == 1 + ((projT1 x n + projT1 h n) * projT1 x n)).
  { setoid_rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_mult (real_plus x h) x) n)).
    setoid_rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus x h) x n)).
    setoid_rewrite (qeqT_imp_qeq _ _ (real_plus_proj x h n)).
    cbn [projT1 real_one].
    ring. }
  assert (HD34 : QleT' (3#4) (projT1 (real_plus real_one (real_mult (real_plus x h) x)) n)).
  { apply (qleT'_trans (3#4) (1 + ((projT1 x n + projT1 h n) * projT1 x n))
             (projT1 (real_plus real_one (real_mult (real_plus x h) x)) n)).
    - apply abl9b_q_dom34.
      + exact (Hx n).
      + exact (HN4 n Hn4).
    - apply (qeq_imp_qle _ _ (qeq_imp_qeqT _ _ (Qeq_sym _ _ HDproj))). }
  assert (Hwv : projT1 (abl9b_w x h Hd) n
                == projT1 h n * Qinv (projT1 (real_plus real_one
                       (real_mult (real_plus x h) x)) n)).
  { unfold abl9b_w.
    setoid_rewrite (qeqT_imp_qeq _ _ (real_mult_proj h (real_inv_pos (real_plus real_one
      (real_mult (real_plus x h) x)) Hd) n)).
    rewrite (qeqT_imp_qeq _ _ (HNinv n (NatLe_lift _ _ Hninv))).
    rewrite HDproj.
    reflexivity. }
  destruct (abl9b_q_wbnd (projT1 h n)
             (projT1 (real_plus real_one (real_mult (real_plus x h) x)) n)
             HD34 (HN4 n Hn4)) as [Hb43 Hb13].
  assert (Hab : Qabs (projT1 (abl9b_w x h Hd) n)
                == Qabs (projT1 h n
                         * Qinv (projT1 (real_plus real_one
                              (real_mult (real_plus x h) x)) n))).
  { apply (Qabs_wd _ _). exact Hwv. }
  split.
  - apply (qleT'_trans (Qabs (projT1 (abl9b_w x h Hd) n))
             (Qabs (projT1 h n * Qinv (projT1 (real_plus real_one
                  (real_mult (real_plus x h) x)) n)))
             (Qmult (4#3) (Qabs (projT1 h n)))).
    + apply qeq_imp_qle. apply qeq_imp_qeqT. exact Hab.
    + exact Hb43.
  - apply (qleT'_trans (Qabs (projT1 (abl9b_w x h Hd) n))
             (Qabs (projT1 h n * Qinv (projT1 (real_plus real_one
                  (real_mult (real_plus x h) x)) n)))
             (1#3)).
    + apply qeq_imp_qle. apply qeq_imp_qeqT. exact Hab.
    + exact Hb13.
Defined.

Definition abl9b_wc (x h : Real)
  (Hd : real_lt real_zero (real_plus real_one (real_mult (real_plus x h) x))) : Real :=
  real_min (real_max (abl9b_w x h Hd) (real_const (-1))) (real_const 1).

Lemma abl9b_w_clamp_dom : forall (w : Real),
  forall n : nat,
  QleT' (Qabs (projT1 (real_min (real_max w (real_const (-1))) (real_const 1)) n)) 1.
Proof.
  intros w n.
  assert (H1 : projT1 (real_min (real_max w (real_const (-1))) (real_const 1)) n
               == Qmin (Qmax (projT1 w n) (-1)) 1).
  { setoid_rewrite (qeqT_imp_qeq _ _ (real_min_proj (real_max w (real_const (-1)))
                                      (real_const 1) n)).
    setoid_rewrite (qeqT_imp_qeq _ _ (real_max_proj w (real_const (-1)) n)).
    setoid_rewrite (qeqT_imp_qeq _ _ (real_const_proj (-1) n)).
    setoid_rewrite (qeqT_imp_qeq _ _ (real_const_proj 1 n)).
    reflexivity. }
  apply Qle_to_QleT'.
  apply Qabs_Qle_condition. split.
  - rewrite H1. apply Q.min_glb.
    + apply Q.le_max_r.
    + unfold Qle. simpl. lia.
  - rewrite H1. apply Q.le_min_r.
Defined.

Lemma abl9b_wc_id_pt : forall (w : Real) (n : nat),
  QleT' (Qabs (projT1 w n)) (1#3) ->
  QeqT (projT1 (real_min (real_max w (real_const (-1))) (real_const 1)) n)
       (projT1 w n).
Proof.
  intros w n Hb.
  apply QleT'_to_Qle in Hb.
  apply Qabs_Qle_condition in Hb.
  destruct Hb as [Hlo Hhi].
  assert (Hid : Qmin (Qmax (projT1 w n) (-1)) 1 == projT1 w n).
  { apply qeqT_imp_qeq.
    apply abl9b_q_clamp_id; apply Qle_to_QleT'.
    - apply (Qle_trans (-1) (-(1#3)) (projT1 w n)).
      + unfold Qle. simpl. lia.
      + exact Hlo.
    - apply (Qle_trans (projT1 w n) (1#3) 1).
      + exact Hhi.
      + unfold Qle. simpl. lia. }
  apply qeq_imp_qeqT.
  setoid_rewrite (qeqT_imp_qeq _ _ (real_min_proj (real_max w (real_const (-1)))
                                    (real_const 1) n)).
  setoid_rewrite (qeqT_imp_qeq _ _ (real_max_proj w (real_const (-1)) n)).
  setoid_rewrite (qeqT_imp_qeq _ _ (real_const_proj (-1) n)).
  setoid_rewrite (qeqT_imp_qeq _ _ (real_const_proj 1 n)).
  exact Hid.
Defined.

(* ============================================================ *)
(* Main assembly.                                                *)
(* ============================================================ *)

Lemma abl9b :
  forall (x : Real) (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1),
  (forall (h : Real) (Hh4 : real_lt (real_abs h) (real_const (1 # 4)))
     (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1),
   real_eq (real_plus (cauchy_real_arctan (real_plus x h) Hxh)
              (real_opp (cauchy_real_arctan x Hx)))
           (cauchy_real_arctan (abl9b_wc x h (abl9b_dom_pos x h Hx Hh4))
              (abl9b_w_clamp_dom (abl9b_w x h (abl9b_dom_pos x h Hx Hh4))))) ->
  forall (eps : Real), real_lt real_zero eps ->
  sigT (fun delta : Real =>
    And (real_lt real_zero delta)
        (forall (h : Real), real_lt (real_abs h) delta ->
          forall (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x h) n)) 1),
          forall (eps' : Real), real_lt real_zero eps' ->
          real_le (real_abs (real_plus (cauchy_real_arctan (real_plus x h) Hxh)
                     (real_opp (real_plus (cauchy_real_arctan x Hx)
                                (real_mult (real_inv_pos (real_plus real_one (real_mult x x))
                                                        (b5a_one_plus_sq_pos x)) h)))))
                  (real_plus (real_mult eps (real_abs h)) eps'))).
Proof.
  intros x Hx Hdiff eps Heps.
  assert (Hlt4 : Qlt 0 (1#4)) by (unfold Qlt; simpl; lia).
  assert (Hlt8 : Qlt 0 (1#8)) by (unfold Qlt; simpl; lia).
  assert (Hlt2 : Qlt 0 (1#2)) by (unfold Qlt; simpl; lia).
  assert (Hlt16 : Qlt 0 (1#16)) by (unfold Qlt; simpl; lia).
  assert (Heps8 : real_lt real_zero (real_mult (real_const (1#8)) eps))
    by (apply abl9_qscale_pos; [exact Hlt8 | exact Heps]).
  destruct (abl_atan_small_incr (real_mult (real_const (1#8)) eps) Heps8)
    as [d8 [Hd8pos Hstep8]].
  assert (Hd8h : real_lt real_zero (real_mult (real_const (1#2)) d8))
    by (apply abl9_qscale_pos; [exact Hlt2 | exact Hd8pos]).
  assert (Hepsc : real_lt real_zero (real_mult (real_const (1#16)) eps))
    by (apply abl9_qscale_pos; [exact Hlt16 | exact Heps]).
  exists (real_min (real_min (real_const (1#4)) (real_mult (real_const (1#2)) d8))
                  (real_mult (real_const (1#16)) eps)).
  split.
  - apply real_min_pos.
    + apply real_min_pos.
      * apply real_const_pos. apply Qlt_to_QltT. exact Hlt4.
      * exact Hd8h.
    + exact Hepsc.
  - intros h Hh Hxh eps' Heps'.
    (* delta arm splitting *)
    assert (HhA : real_lt (real_abs h)
              (real_min (real_const (1#4)) (real_mult (real_const (1#2)) d8))).
    { apply (real_min_lt_l h (real_min (real_const (1#4)) (real_mult (real_const (1#2)) d8))
                             (real_mult (real_const (1#16)) eps)). exact Hh. }
    assert (Hh14 : real_lt (real_abs h) (real_const (1#4))).
    { apply (real_min_lt_l h (real_const (1#4)) (real_mult (real_const (1#2)) d8)). exact HhA. }
    assert (HhW : real_lt (real_abs h) (real_mult (real_const (1#2)) d8)).
    { apply (real_min_lt_r h (real_const (1#4)) (real_mult (real_const (1#2)) d8)). exact HhA. }
    assert (Hh16 : real_lt (real_abs h) (real_mult (real_const (1#16)) eps)).
    { apply (real_min_lt_r h (real_min (real_const (1#4)) (real_mult (real_const (1#2)) d8))
                             (real_mult (real_const (1#16)) eps)). exact Hh. }
    set (Hd := abl9b_dom_pos x h Hx Hh14).
    assert (Hwb := abl9b_w_bounds x h Hx Hh14 Hd).
    destruct Hwb as [Nw HNw].
    destruct Hd8pos as [ed [HedT [Nd HNd]]].
    destruct HhW as [eh8 [Heh8T [Nh8 HNh8]]].
    assert (Hed0 : Qlt 0 ed) by (apply QltT_to_Qlt; exact HedT).
    assert (Heh80 : Qlt 0 eh8) by (apply QltT_to_Qlt; exact Heh8T).
    assert (Hh8 : forall n : nat, (Nh8 <= n)%nat ->
              Qlt (Qabs (projT1 h n)) (Qmult (1#2) (projT1 d8 n))).
    { intros n Hn.
      assert (Heq : Qminus (Qmult (1#2) (projT1 d8 n)) (Qabs (projT1 h n))
                    == Qminus (projT1 (real_mult (real_const (1#2)) d8) n)
                              (projT1 (real_abs h) n)).
      { setoid_rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_const (1#2)) d8 n)).
        setoid_rewrite (qeqT_imp_qeq _ _ (real_const_proj (1#2) n)).
        setoid_rewrite (qeqT_imp_qeq _ _ (real_abs_proj h n)). reflexivity. }
      pose proof (HNh8 n (NatLe_lift _ _ Hn)) as HH.
      apply QltT_to_Qlt in HH.
      rewrite <- Heq in HH.
      assert (Heh80' : Qlt 0 eh8) by (apply QltT_to_Qlt; exact Heh8T).
      nra. }
    assert (Hd8lt : forall n : nat, (Nd <= n)%nat -> Qlt ed (projT1 d8 n)).
    { intros n Hn. apply QltT_to_Qlt.
      apply (qltT_eq_compat_r (projT1 d8 n)
                              (Qminus (projT1 d8 n) (projT1 real_zero n)) ed).
      - apply qeq_imp_qeqT. cbn [projT1 real_zero]. ring.
      - exact (HNd n (NatLe_lift _ _ Hn)). }
    assert (Hwlt : real_lt (real_abs (abl9b_wc x h Hd)) d8).
    { unfold real_lt.
      exists (Qmult (1#4) ed).
      split.
      - apply Qlt_to_QltT. apply (Qmult_lt_0_compat (1#4) ed).
        + exact Hlt4. + exact Hed0.
      - exists (Nat.max (Nat.max Nd Nh8) Nw).
        intros n Hn.
        apply NatLe_drop in Hn.
        assert (Hnd : (Nd <= n)%nat) by lia.
        assert (Hnh : (Nh8 <= n)%nat) by lia.
        assert (Hnw : NatLe Nw n) by (apply NatLe_lift; lia).
        destruct (HNw n Hnw) as [Hw43 Hw13b].
        assert (Hcid : projT1 (abl9b_wc x h Hd) n == projT1 (abl9b_w x h Hd) n)
          by exact (qeqT_imp_qeq _ _ (abl9b_wc_id_pt (abl9b_w x h Hd) n Hw13b)).
        pose proof (qeqT_imp_qeq _ _ (real_abs_proj (abl9b_wc x h Hd) n)) as HabsW.
        apply Qlt_to_QltT.
        rewrite HabsW. rewrite Hcid.
        assert (Hwn0 : Qle 0 (Qabs (projT1 (abl9b_w x h Hd) n))) by apply Qabs_nonneg.
        assert (Hhn0 : Qle 0 (Qabs (projT1 h n))) by apply Qabs_nonneg.
        assert (Hw43q : Qle (Qabs (projT1 (abl9b_w x h Hd) n))
                          (Qmult (4#3) (Qabs (projT1 h n))))
          by (apply QleT'_to_Qle; exact Hw43).
        assert (Hh8' : Qlt (Qabs (projT1 h n)) (Qmult (1#2) (projT1 d8 n)))
          by (apply Hh8; exact Hnh).
        assert (Hd8' : Qlt ed (projT1 d8 n)) by (apply Hd8lt; exact Hnd).
        nra. }
    assert (Heps14 : real_lt real_zero (real_mult (real_const (1#4)) eps'))
      by (apply abl9_qscale_pos; [exact Hlt4 | exact Heps']).
    assert (Hwc : forall n : nat, QleT' (Qabs (projT1 (abl9b_wc x h Hd) n)) 1)
      by exact (abl9b_w_clamp_dom (abl9b_w x h Hd)).
    specialize (Hstep8 (abl9b_wc x h Hd) Hwlt Hwc (real_mult (real_const (1#4)) eps') Heps14).
    destruct (b5i_abs_le_pointwise
                (real_plus (cauchy_real_arctan (abl9b_wc x h Hd) Hwc)
                           (real_opp (abl9b_wc x h Hd)))
                (real_plus (real_mult (real_mult (real_const (1#8)) eps)
                            (real_abs (abl9b_wc x h Hd)))
                           (real_mult (real_const (1#4)) eps'))
                Hstep8 (real_mult (real_const (1#4)) eps') Heps14)
      as [N1 HN1].
    destruct (b5n_eps_proj_lt eps' Heps') as [e1 [He1T [Ne1 He1lt]]].
    destruct (b5n_eps_proj_lt eps Heps) as [e0 [He0T [Ne0 He0lt]]].
    destruct Hh16 as [eh16 [Heh16T [Nh16 HNh16]]].
    assert (Heh160 : Qlt 0 eh16) by (apply QltT_to_Qlt; exact Heh16T).
    assert (Hh16lt : forall n : nat, (Nh16 <= n)%nat ->
              Qlt (Qabs (projT1 h n)) (Qmult (1#16) (projT1 eps n))).
    { intros n Hn.
      assert (Heq : Qminus (Qmult (1#16) (projT1 eps n)) (Qabs (projT1 h n))
                    == Qminus (projT1 (real_mult (real_const (1#16)) eps) n)
                              (projT1 (real_abs h) n)).
      { setoid_rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_const (1#16)) eps n)).
        setoid_rewrite (qeqT_imp_qeq _ _ (real_const_proj (1#16) n)).
        setoid_rewrite (qeqT_imp_qeq _ _ (real_abs_proj h n)). reflexivity. }
      pose proof (HNh16 n (NatLe_lift _ _ Hn)) as HH.
      apply QltT_to_Qlt in HH.
      rewrite <- Heq in HH.
      assert (Heh160' : Qlt 0 eh16) by (apply QltT_to_Qlt; exact Heh16T).
      nra. }
    assert (HetaT : QltT 0 (Qmult (1#16) e1)).
    { apply Qlt_to_QltT. apply (Qmult_lt_0_compat (1#16) e1).
      - exact Hlt16.
      - apply QltT_to_Qlt. exact He1T. }
    destruct (Hdiff h Hh14 Hxh (Qmult (1#16) e1) HetaT) as [N2 HN2].
    destruct (abl9b_h_abs_tail h Hh14) as [N4 HN4t].
    destruct (real_inv_proj (real_plus real_one (real_mult (real_plus x h) x)) Hd)
      as [NinvD HNinvD].
    destruct (real_inv_proj (real_plus real_one (real_mult x x)) (b5a_one_plus_sq_pos x))
      as [Ninv2 HNinv2].
    left.
    exists (Qmult (1#16) e1). split.
    + exact HetaT.
    + exists (Nat.max (Nat.max (Nat.max N1 N2) (Nat.max Nd Nh8))
             (Nat.max (Nat.max Nh16 Nw)
                      (Nat.max (Nat.max N4 NinvD)
                               (Nat.max (Nat.max Ninv2 Ne1) Ne0)))).
      intros n Hn.
      apply NatLe_drop in Hn.
      assert (Hn1 : (N1 <= n)%nat) by lia.
      assert (Hn2 : (N2 <= n)%nat) by lia.
      assert (Hnd : (Nd <= n)%nat) by lia.
      assert (Hnh : (Nh8 <= n)%nat) by lia.
      assert (Hnh16 : (Nh16 <= n)%nat) by lia.
      assert (Hnw : NatLe Nw n) by (apply NatLe_lift; lia).
      assert (Hn4 : NatLe N4 n) by (apply NatLe_lift; lia).
      assert (HninvD : (NinvD <= n)%nat) by lia.
      assert (Hninv2 : (Ninv2 <= n)%nat) by lia.
      assert (Hne0 : NatLe Ne0 n) by (apply NatLe_lift; lia).
      assert (Hne1 : NatLe Ne1 n) by (apply NatLe_lift; lia).
      set (en := projT1 eps n). set (en' := projT1 eps' n).
      set (hn := Qabs (projT1 h n)).
      set (wn := projT1 (abl9b_wc x h Hd) n).
      set (wnr := projT1 (abl9b_w x h Hd) n).
      set (xnp := projT1 x n). set (hnp := projT1 h n).
      set (Dv := 1 + ((xnp + hnp) * xnp)).
      set (Ev := 1 + (xnp * xnp)).
      set (atanxh := arctan_partial n (projT1 (real_plus x h) n)).
      set (atanx := arctan_partial n (projT1 x n)).
      set (atanw := arctan_partial n wn).
      assert (Hen' : Qle e1 en')
        by (apply Qlt_le_weak; apply QltT_to_Qlt; exact (He1lt n Hne1)).
      assert (He1pos : Qle 0 en')
        by (apply (Qle_trans 0 e1 en');
            [apply Qlt_le_weak; apply QltT_to_Qlt; exact He1T | exact Hen']).
      assert (Hepos : Qle 0 en).
      { apply (Qle_trans 0 e0 en).
        - apply Qlt_le_weak. apply QltT_to_Qlt. exact He0T.
        - apply Qlt_le_weak. apply QltT_to_Qlt. exact (He0lt n Hne0). }
      assert (Hhn0 : Qle 0 hn) by apply Qabs_nonneg.
      assert (Hh16n : Qlt hn (Qmult (1#16) en)) by (apply Hh16lt; exact Hnh16).
      destruct (HNw n Hnw) as [Hw43 Hw13b].
      assert (Hw43q : Qle (Qabs wnr) (Qmult (4#3) hn))
        by (apply QleT'_to_Qle; exact Hw43).
      assert (Hw13q : Qle (Qabs wnr) (1#3))
        by (apply QleT'_to_Qle; exact Hw13b).
      assert (Hcid : wn == wnr)
        by exact (qeqT_imp_qeq _ _ (abl9b_wc_id_pt (abl9b_w x h Hd) n Hw13b)).
      assert (HDproj : projT1 (real_plus real_one (real_mult (real_plus x h) x)) n == Dv).
      { setoid_rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_mult (real_plus x h) x) n)).
        setoid_rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus x h) x n)).
        setoid_rewrite (qeqT_imp_qeq _ _ (real_plus_proj x h n)).
        cbn [projT1 real_one]. reflexivity. }
      assert (HD34 : Qle (3#4) Dv).
      { apply QleT'_to_Qle.
        unfold Dv.
        apply abl9b_q_dom34.
        + exact (Hx n).
        + exact (HN4t n Hn4). }
      assert (Hwv : wnr == hnp * Qinv Dv).
      { unfold wnr.
        setoid_rewrite (qeqT_imp_qeq _ _ (real_mult_proj h (real_inv_pos (real_plus real_one
                  (real_mult (real_plus x h) x)) Hd) n)).
        rewrite (qeqT_imp_qeq _ _ (HNinvD n (NatLe_lift _ _ HninvD))).
        rewrite HDproj. reflexivity. }
      assert (HEproj : projT1 (real_plus real_one (real_mult x x)) n == Ev).
      { setoid_rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_mult x x) n)).
        setoid_rewrite (qeqT_imp_qeq _ _ (real_mult_proj x x n)).
        cbn [projT1 real_one]. reflexivity. }
      assert (HE1 : Qle 1 Ev).
      { unfold Ev. apply (Qle_trans 1 (1 + 0) (1 + xnp * xnp)).
        - unfold Qle. simpl. lia.
        - apply Qplus_le_compat.
          + unfold Qle. simpl. lia.
          + apply QleT'_to_Qle. apply Qsquare_nonneg. }
      assert (Hiv : projT1 (real_mult (real_inv_pos (real_plus real_one (real_mult x x))
                                 (b5a_one_plus_sq_pos x)) h) n
                == Qinv Ev * hnp).
      { setoid_rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_inv_pos (real_plus real_one (real_mult x x))
                   (b5a_one_plus_sq_pos x)) h n)).
        rewrite (qeqT_imp_qeq _ _ (HNinv2 n (NatLe_lift _ _ Hninv2))). rewrite HEproj. reflexivity. }
      assert (Hapw : projT1 (cauchy_real_arctan (abl9b_wc x h Hd)
                                (abl9b_w_clamp_dom (abl9b_w x h Hd))) n == atanw).
      { assert (Hapw0 : projT1 (cauchy_real_arctan (abl9b_wc x h Hd)
                                  (abl9b_w_clamp_dom (abl9b_w x h Hd))) n
                        == arctan_partial n (projT1 (abl9b_wc x h Hd) n)).
        { apply qeqT_imp_qeq. apply arctan_real_proj. }
        rewrite Hapw0. fold wn. reflexivity. }
      (* remainder bound |w~ - inv(1+x^2) h| <= (1/2) eps |h| *)
      assert (HR2 : Qle (Qabs (wn - Qinv Ev * hnp)) (Qmult (Qmult (1#2) en) hn)).
      { assert (HpD : Qlt 0 Dv).
        { apply (Qlt_le_trans 0 (3#4) Dv); [unfold Qlt; simpl; lia | exact HD34]. }
        assert (HpE : Qlt 0 Ev).
        { apply (Qlt_le_trans 0 1 Ev); [unfold Qlt; simpl; lia | exact HE1]. }
        assert (HpDE : Qlt 0 (Dv * Ev))
          by (apply (Qmult_lt_0_compat Dv Ev); [exact HpD | exact HpE]).
        assert (HzDE : ~ (Dv * Ev == 0)).
        { intro Hz. rewrite Hz in HpDE.
          exact (Qlt_not_eq 0 0 HpDE (Qeq_refl 0)). }
        assert (HzD : ~ (Dv == 0)).
        { intro Hz.
          assert (Hle0 : Qle Dv 0)
            by (apply QleT'_to_Qle; apply qeq_imp_qle; apply qeq_imp_qeqT; exact Hz).
          assert (Hbad : Qle (3#4) 0)
            by (apply (Qle_trans (3#4) Dv 0); [exact HD34 | exact Hle0]).
          exact (Qlt_not_eq 0 0 (Qlt_le_trans 0 (3#4) 0 Hlt4 Hbad) (Qeq_refl 0)). }
        assert (HzE : ~ (Ev == 0)).
        { intro Hz. rewrite Hz in HpE.
          exact (Qlt_not_eq 0 0 HpE (Qeq_refl 0)). }
        assert (HmD' : Qinv Dv * Dv == 1)
          by (rewrite Qmult_comm; apply Qmult_inv_r; exact HzD).
        assert (HmE' : Qinv Ev * Ev == 1)
          by (rewrite Qmult_comm; apply Qmult_inv_r; exact HzE).
        assert (HmDE : Dv * Ev * Qinv (Dv * Ev) == 1)
          by (apply Qmult_inv_r; exact HzDE).
        assert (Hs2 : (Qinv Dv - Qinv Ev) * (Dv * Ev) == Ev - Dv).
        { assert (Hfac : (Qinv Dv - Qinv Ev) * (Dv * Ev)
                         == (Qinv Dv * Dv) * Ev - (Qinv Ev * Ev) * Dv) by ring.
          rewrite Hfac, HmD', HmE'. ring. }
        assert (Hside : (Ev - Dv) * Qinv (Dv * Ev)
                        == (Qinv Dv - Qinv Ev) * (Dv * Ev) * Qinv (Dv * Ev)).
        { rewrite <- Hs2. reflexivity. }
        assert (Hsplit : Qinv Dv - Qinv Ev == (Ev - Dv) * Qinv (Dv * Ev)).
        { apply (Qeq_trans _ ((Qinv Dv - Qinv Ev) * (Dv * Ev) * Qinv (Dv * Ev))).
          - assert (Hassoc : (Qinv Dv - Qinv Ev) * (Dv * Ev) * Qinv (Dv * Ev)
                             == (Qinv Dv - Qinv Ev) * ((Dv * Ev) * Qinv (Dv * Ev))) by ring.
            rewrite Hassoc, HmDE. ring.
          - exact (Qeq_sym _ _ Hside). }
        assert (Hreg2 : wn - Qinv Ev * hnp == hnp * (Qinv Dv - Qinv Ev)).
        { rewrite Hcid. rewrite Hwv. ring. }
        assert (Hq : Qle (Qinv (Dv * Ev)) (4#3)).
        { assert (Ht1 : QleT' (1 * Qinv (Dv * Ev)) (Qinv (3#4))).
          { apply (b5n_xinv_le 1 (Dv * Ev) (3#4)).
            - exact HpDE.
            - unfold Qlt; simpl; lia.
            - apply (Qmult_le_compat_nonneg (3#4) Dv 1 Ev).
              + split.
                * unfold Qle. simpl; lia.
                * exact HD34.
              + split.
                * unfold Qle. simpl; lia.
                * exact HE1. }
          apply (Qle_trans (Qinv (Dv * Ev)) (1 * Qinv (Dv * Ev)) (4#3)).
          - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
          - apply (Qle_trans (1 * Qinv (Dv * Ev)) (Qinv (3#4)) (4#3)).
            + apply QleT'_to_Qle. exact Ht1.
            + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT.
              reflexivity. }
        assert (Hxa : Qle (Qabs xnp) 1) by (apply QleT'_to_Qle; apply Hx).
        assert (Hxa0 : Qle 0 (Qabs xnp)) by apply Qabs_nonneg.
        assert (Hq0 : Qle 0 (Qinv (Dv * Ev)))
          by (apply Qlt_le_weak; apply Qinv_lt_0_compat; exact HpDE).
        assert (Hedv : Ev - Dv == -(xnp * hnp)).
        { unfold Dv, Ev. ring. }
        apply (Qle_trans _ (Qmult hn (Qabs (Qinv Dv - Qinv Ev))) _).
        - rewrite Hreg2. rewrite Qabs_Qmult.
          replace (Qabs hnp) with hn by reflexivity.
          apply Qle_refl.
        - rewrite Hsplit. rewrite Qabs_Qmult. rewrite Hedv. rewrite Qabs_opp.
          rewrite Qabs_Qmult.
          assert (Habsinv : Qabs (Qinv (Dv * Ev)) == Qinv (Dv * Ev))
            by (apply Qabs_pos; apply Qlt_le_weak;
                apply Qinv_lt_0_compat; exact HpDE).
          rewrite Habsinv.
          replace (Qabs hnp) with hn by reflexivity.
          apply (Qle_trans _ (Qmult (Qmult (4#3) hn) hn)).
          + rewrite (Qmult_comm hn (Qmult (Qmult (Qabs xnp) hn) (Qinv (Dv * Ev)))).
            apply Qmult_le_compat_r.
            * apply (Qle_trans _ (Qmult hn (Qinv (Dv * Ev)))).
              -- apply (Qmult_le_compat_r (Qmult (Qabs xnp) hn) hn (Qinv (Dv * Ev))).
                 ++ apply (Qle_trans _ (Qmult 1 hn)).
                    ** apply Qmult_le_compat_r.
                       --- exact Hxa.
                       --- exact Hhn0.
                    ** apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT.
                       ring.
                 ++ exact Hq0.
              -- rewrite (Qmult_comm hn (Qinv (Dv * Ev))).
                 apply (Qmult_le_compat_r (Qinv (Dv * Ev)) (4#3) hn).
                 ++ exact Hq.
                 ++ exact Hhn0.
            * exact Hhn0.
          + nra. }
      assert (Hw43c : Qle (Qabs wn) (Qmult (4#3) hn)).
      { assert (Hab : Qabs wn == Qabs wnr) by (apply (Qabs_wd _ _); exact Hcid).
        rewrite Hab. exact Hw43q. }
      (* slack projection from the small-increment certificate *)
      assert (HT : Qle (Qabs (projT1 (real_plus (cauchy_real_arctan (abl9b_wc x h Hd) Hwc)
                              (real_opp (abl9b_wc x h Hd))) n))
                       (Qplus (Qmult (Qmult (1#8) en) (Qabs wn)) (Qmult (1#2) en'))).
      { apply (Qle_trans _ (Qplus (projT1 (real_plus (real_mult (real_mult (real_const (1#8)) eps)
              (real_abs (abl9b_wc x h Hd))) (real_mult (real_const (1#4)) eps')) n)
              (projT1 (real_mult (real_const (1#4)) eps') n)) _).
        - apply QleT'_to_Qle. exact (HN1 n (NatLe_lift _ _ Hn1)).
        - assert (HeqB : Qplus (projT1 (real_plus (real_mult (real_mult (real_const (1#8)) eps)
              (real_abs (abl9b_wc x h Hd))) (real_mult (real_const (1#4)) eps')) n)
              (projT1 (real_mult (real_const (1#4)) eps') n)
              == Qplus (Qmult (Qmult (1#8) en) (Qabs wn)) (Qmult (1#2) en')).
          { setoid_rewrite (qeqT_imp_qeq _ _ (real_plus_proj (real_mult (real_mult (real_const (1#8)) eps)
              (real_abs (abl9b_wc x h Hd))) (real_mult (real_const (1#4)) eps') n)).
            setoid_rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_mult (real_const (1#8)) eps)
              (real_abs (abl9b_wc x h Hd)) n)).
            setoid_rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_const (1#8)) eps n)).
            setoid_rewrite (qeqT_imp_qeq _ _ (real_const_proj (1#8) n)).
            setoid_rewrite (qeqT_imp_qeq _ _ (real_abs_proj (abl9b_wc x h Hd) n)).
            setoid_rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_const (1#4)) eps' n)).
            setoid_rewrite (qeqT_imp_qeq _ _ (real_const_proj (1#4) n)).
            fold wn. fold en. fold en'.
            ring. }
          rewrite HeqB. apply Qle_refl. }
      assert (HTval : projT1 (real_plus (cauchy_real_arctan (abl9b_wc x h Hd) Hwc)
                              (real_opp (abl9b_wc x h Hd))) n == atanw - wn).
      { setoid_rewrite (qeqT_imp_qeq _ _ (real_plus_proj (cauchy_real_arctan (abl9b_wc x h Hd) Hwc)
                          (real_opp (abl9b_wc x h Hd)) n)).
        rewrite (qeqT_imp_qeq _ _ (arctan_real_proj (abl9b_wc x h Hd) Hwc n)).
        setoid_rewrite (qeqT_imp_qeq _ _ (real_opp_proj (abl9b_wc x h Hd) n)).
        fold wn. reflexivity. }
      assert (HT2 : Qle (Qabs (atanw - wn))
                        (Qplus (Qmult (Qmult (1#8) en) (Qabs wn)) (Qmult (1#2) en'))).
      { rewrite <- HTval. exact HT. }
      assert (HApval : projT1 (real_plus (cauchy_real_arctan (real_plus x h) Hxh)
                                (real_opp (cauchy_real_arctan x Hx))) n == atanxh - atanx).
      { setoid_rewrite (qeqT_imp_qeq _ _ (real_plus_proj (cauchy_real_arctan (real_plus x h) Hxh)
                          (real_opp (cauchy_real_arctan x Hx)) n)).
        rewrite (qeqT_imp_qeq _ _ (arctan_real_proj (real_plus x h) Hxh n)).
        setoid_rewrite (qeqT_imp_qeq _ _ (real_opp_proj (cauchy_real_arctan x Hx) n)).
        rewrite (qeqT_imp_qeq _ _ (arctan_real_proj x Hx n)). reflexivity. }
      assert (HAp : projT1 (real_plus (cauchy_real_arctan (real_plus x h) Hxh)
                (real_opp (real_plus (cauchy_real_arctan x Hx)
                           (real_mult (real_inv_pos (real_plus real_one (real_mult x x))
                                                   (b5a_one_plus_sq_pos x)) h)))) n
                == atanxh - (atanx + Qinv Ev * hnp)).
      { setoid_rewrite (qeqT_imp_qeq _ _ (real_plus_proj (cauchy_real_arctan (real_plus x h) Hxh)
                          (real_opp (real_plus (cauchy_real_arctan x Hx)
                             (real_mult (real_inv_pos (real_plus real_one (real_mult x x))
                                                     (b5a_one_plus_sq_pos x)) h))) n)).
        rewrite (qeqT_imp_qeq _ _ (arctan_real_proj (real_plus x h) Hxh n)).
        setoid_rewrite (qeqT_imp_qeq _ _ (real_opp_proj (real_plus (cauchy_real_arctan x Hx)
                           (real_mult (real_inv_pos (real_plus real_one (real_mult x x))
                                                   (b5a_one_plus_sq_pos x)) h)) n)).
        setoid_rewrite (qeqT_imp_qeq _ _ (real_plus_proj (cauchy_real_arctan x Hx)
                          (real_mult (real_inv_pos (real_plus real_one (real_mult x x))
                                                  (b5a_one_plus_sq_pos x)) h) n)).
        rewrite (qeqT_imp_qeq _ _ (arctan_real_proj x Hx n)).
        setoid_rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_inv_pos (real_plus real_one (real_mult x x))
                                  (b5a_one_plus_sq_pos x)) h n)).
        rewrite (qeqT_imp_qeq _ _ (HNinv2 n (NatLe_lift _ _ Hninv2))). rewrite HEproj. reflexivity. }
      assert (Hdfpt : Qlt (Qabs (atanxh - atanx - atanw)) (Qmult (1#16) e1)).
      { assert (HeqA : Qabs (projT1 (real_plus (cauchy_real_arctan (real_plus x h) Hxh)
                            (real_opp (cauchy_real_arctan x Hx))) n
                          - projT1 (cauchy_real_arctan (abl9b_wc x h Hd)
                              (abl9b_w_clamp_dom (abl9b_w x h Hd))) n)
                       == Qabs (atanxh - atanx - atanw)).
        { apply (Qabs_wd _ _).
          setoid_rewrite (qeqT_imp_qeq _ _ (real_plus_proj (cauchy_real_arctan (real_plus x h) Hxh)
                              (real_opp (cauchy_real_arctan x Hx)) n)).
          rewrite (qeqT_imp_qeq _ _ (arctan_real_proj (real_plus x h) Hxh n)).
          setoid_rewrite (qeqT_imp_qeq _ _ (real_opp_proj (cauchy_real_arctan x Hx) n)).
          rewrite (qeqT_imp_qeq _ _ (arctan_real_proj x Hx n)).
          rewrite Hapw.
          fold atanxh. fold atanx. ring. }
        apply QltT_to_Qlt.
        exact (qltT_eq_compat_l (Qabs (projT1 (real_plus (cauchy_real_arctan (real_plus x h) Hxh)
                            (real_opp (cauchy_real_arctan x Hx))) n
                          - projT1 (cauchy_real_arctan (abl9b_wc x h Hd)
                              (abl9b_w_clamp_dom (abl9b_w x h Hd))) n))
                (Qabs (atanxh - atanx - atanw))
                (Qmult (1#16) e1)
                (qeq_imp_qeqT _ _ HeqA)
                (HN2 n (NatLe_lift _ _ Hn2))). }
      (* master bound *)
      assert (Hfin : Qle (Qabs (atanxh - (atanx + Qinv Ev * hnp)))
                (Qplus (Qmult (2#3) (Qmult en hn))
                       (Qplus (Qmult (5#8) en') (Qmult (1#16) e1)))).
      { assert (Hreg3 : atanxh - (atanx + Qinv Ev * hnp)
                  == (atanxh - atanx - atanw)
                     + ((atanw - wn) + (wn - Qinv Ev * hnp)))
        by ring.
        rewrite Hreg3.
        apply (Qle_trans _ (Qplus (Qabs (atanxh - atanx - atanw))
                (Qabs ((atanw - wn) + (wn - Qinv Ev * hnp)))) _).
        - apply Qabs_triangle.
        - apply (Qle_trans _ (Qplus (Qabs (atanxh - atanx - atanw))
                (Qplus (Qabs (atanw - wn)) (Qabs (wn - Qinv Ev * hnp)))) _).
          + apply Qplus_le_compat. apply Qle_refl. apply Qabs_triangle.
          + apply (Qle_trans _ (Qplus (Qmult (1#16) e1)
                    (Qplus (Qplus (Qmult (Qmult (1#8) en) (Qabs wn)) (Qmult (1#2) en'))
                           (Qmult (Qmult (1#2) en) hn)))).
            * apply Qplus_le_compat.
              -- apply Qlt_le_weak. exact Hdfpt.
              -- apply (Qplus_le_compat (Qabs (atanw - wn))
                          (Qplus (Qmult (Qmult (1#8) en) (Qabs wn)) (Qmult (1#2) en'))
                          (Qabs (wn - Qinv Ev * hnp)) (Qmult (Qmult (1#2) en) hn)).
                 ++ exact HT2.
                 ++ exact HR2.
            * apply (Qle_trans _ (Qplus (Qmult (1#16) e1)
                    (Qplus (Qplus (Qmult (Qmult (1#8) en) (Qmult (4#3) hn))
                                  (Qmult (1#2) en'))
                           (Qmult (Qmult (1#2) en) hn)))).
              -- apply Qplus_le_compat.
                 ++ apply Qle_refl.
                 ++ apply Qplus_le_compat.
                    ** apply (Qplus_le_compat (Qmult (Qmult (1#8) en) (Qabs wn))
                                  (Qmult (Qmult (1#8) en) (Qmult (4#3) hn))
                                  (Qmult (1#2) en') (Qmult (1#2) en')).
                       --- apply (Qmult_le_compat_nonneg (Qmult (1#8) en)
                                     (Qmult (1#8) en) (Qabs wn) (Qmult (4#3) hn)).
                       +++ split.
                           { apply (Qmult_le_0_compat (1#8) en);
                               [unfold Qle; simpl; lia | exact Hepos]. }
                           { apply Qle_refl. }
                       +++ split.
                           { apply Qabs_nonneg. }
                           { exact Hw43c. }
                       --- apply Qle_refl.
                    ** apply Qle_refl.
              -- nra. }
      (* final arithmetic *)
      apply Qlt_to_QltT.
      setoid_rewrite (qeqT_imp_qeq _ _ (real_plus_proj (real_mult eps (real_abs h)) eps' n)).
      setoid_rewrite (qeqT_imp_qeq _ _ (real_mult_proj eps (real_abs h) n)).
      setoid_rewrite (qeqT_imp_qeq _ _ (real_abs_proj h n)).
      setoid_rewrite (qeqT_imp_qeq _ _ (real_abs_proj (real_plus (cauchy_real_arctan (real_plus x h) Hxh)
                (real_opp (real_plus (cauchy_real_arctan x Hx)
                           (real_mult (real_inv_pos (real_plus real_one (real_mult x x))
                                                   (b5a_one_plus_sq_pos x)) h)))) n)).
      rewrite HAp.
      assert (HfE : projT1 eps n == en) by reflexivity.
      assert (HfE' : projT1 eps' n == en') by reflexivity.
      assert (HfH : Qabs (projT1 h n) == hn) by reflexivity.
      rewrite HfE, HfE', HfH.
      assert (HltE1 : Qlt 0 e1) by (apply QltT_to_Qlt; exact He1T).
      assert (HltEn : Qlt e1 en') by (apply QltT_to_Qlt; exact (He1lt n Hne1)).
      nra.
Defined.

(* ============================================================ *)
(* Assumption audit: one line per theorem.                       *)
(* ============================================================ *)

Print Assumptions abl9b_q_dom34.
Print Assumptions abl9b_q_dom_T.
Print Assumptions abl9b_q_wbnd.
Print Assumptions abl9b_q_clamp_bnd.
Print Assumptions abl9b_q_clamp_id.
Print Assumptions abl9b_h_abs_tail.
Print Assumptions abl9b_dom_pos.
Print Assumptions abl9b_w_bounds.
Print Assumptions abl9b_w_clamp_dom.
Print Assumptions abl9b_wc_id_pt.
Print Assumptions abl9b.
