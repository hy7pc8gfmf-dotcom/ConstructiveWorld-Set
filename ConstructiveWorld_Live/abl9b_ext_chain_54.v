(* ========================================================================= *)
(* Module   : abl9b_ext_chain_54                                             *)
(* Mission. Pointwise toolkit for the scaled interior-point chain m -> inf   *)
(*            on the Cauchy-real layer: (1) reciprocal Lipschitz bound on    *)
(*            [3/4,inf): |inv a - inv b| <= (16/9)|a-b|; (2) 1-Lipschitz     *)
(*            clamp min(max(x,-1),1); (3) explicit 1/m rate of k_m :=       *)
(*            1 - 1/m scaling; (4) three-term eps closure                  *)
(*            |LHS-RHS| <= |LHS-LHS_m|+|LHS_m-RHS_m|+|RHS_m-RHS| over the   *)
(*            cv/lk/dm0 certificates, its b5b_ap_uniform instantiation,     *)
(*            the scaled witness w_m := h_m*inv(D_m), and the real_eq <->   *)
(*            (M1,Nv) tail translation trio.                               *)
(* Dependencies. S01_BaseRing; S02_CauchyComplete; S03_QExp;                 *)
(*            S09_EntropyReal; S11_TP3B5; abl9b_skeleton_30;                *)
(*            abl_arctan_diff_20; Stdlib QArith/Qabs/Qround/Qminmax/List/   *)
(*            Bool/Arith/Setoid/Morphisms/Lia/Lqa.                         *)
(* References. b5b_ap_uniform S11:7163; arctan_real_proj S11:938;            *)
(*            atan_third_sum S11:847; b3_qmult_le_l S11:3645;                *)
(*            b3r_one_proj S11:4486; b5n_xinv_le S11:12071; cw_unit         *)
(*            S11:6717; q_arch_inv S02:1831; qltT_eq_compat_r S02:483;      *)
(*            QeqT S02:227; QleT' S02:212; real_lt/le/eq S02:582-586;       *)
(*            real_inv_pos S03:6968; real_inv_proj S09:1504;                *)
(*            abl9b_w abl9b_skeleton_30:200.                               *)
(* Constructivity. Conclusion faces are Set-carried: QltT/QleT'/QeqT         *)
(*            bool-reflection forms, real_lt/real_le/real_eq, sigT          *)
(*            certificates embedding only QltT/QleT'; no Prop enters a      *)
(*            Set carrier. Prop faces stay in proofs, hypotheses and        *)
(*            helper bridges. Zero axioms, zero classical logic, zero       *)
(*            surrender commands; Definitions transparent, Qed on lemmas.  *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" this file.    *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S09_EntropyReal.
Require Import S11_TP3B5.
Require Import abl9b_skeleton_30.
Require Import abl_arctan_diff_20.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround
               Lists.List Bool.Bool Arith.Arith.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Lia QArith.Qminmax.
From Stdlib Require Import Lqa.

(* ============================================================ *)
(* Bridge infrastructure: the landed modules state projection    *)
(* facts in the decidable Set form QeqT; rewriting consumes the  *)
(* constructive Prop face (Qeq, registered in S11), so the       *)
(* Prop-typed bridges below lift each QeqT fact once.            *)
(* ============================================================ *)

Lemma qeq_le_p : forall a b : Q, a == b -> Qle a b.
Proof.
  intros a b Hab.
  apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. exact Hab.
Qed.

Lemma prj_plus : forall (x y : Real) (n : nat),
  projT1 (real_plus x y) n == projT1 x n + projT1 y n.
Proof. intros x y n. apply qeqT_imp_qeq. apply real_plus_proj. Qed.

Lemma prj_mult : forall (x y : Real) (n : nat),
  projT1 (real_mult x y) n == projT1 x n * projT1 y n.
Proof. intros x y n. apply qeqT_imp_qeq. apply real_mult_proj. Qed.

Lemma prj_opp : forall (x : Real) (n : nat),
  projT1 (real_opp x) n == - projT1 x n.
Proof. intros x n. apply qeqT_imp_qeq. apply real_opp_proj. Qed.

Lemma prj_const : forall (c : Q) (n : nat),
  projT1 (real_const c) n == c.
Proof. intros c n. apply qeqT_imp_qeq. apply real_const_proj. Qed.

Lemma prj_abs : forall (x : Real) (n : nat),
  projT1 (real_abs x) n == Qabs (projT1 x n).
Proof. intros x n. apply qeqT_imp_qeq. apply real_abs_proj. Qed.

Lemma prj_one : forall n : nat, projT1 real_one n == 1.
Proof. intros n. apply qeqT_imp_qeq. apply b3r_one_proj. Qed.

Lemma prj_arctan : forall (x : Real) (Hx : cw_unit x) (n : nat),
  projT1 (cauchy_real_arctan x Hx) n == arctan_partial n (projT1 x n).
Proof. intros x Hx n. apply qeqT_imp_qeq. apply arctan_real_proj. Qed.

Lemma qmult_le_l_q : forall a b c : Q, Qle 0 c -> Qle a b -> Qle (c * a) (c * b).
Proof.
  intros a b c Hc Hab. apply QleT'_to_Qle. apply b3_qmult_le_l; assumption.
Qed.

Lemma leb_true : forall n m : nat, (n <= m)%nat -> (n <=? m) = true.
Proof.
  intros n m H. apply (proj2 (Nat.leb_le n m)). exact H.
Qed.

(* ============================================================ *)
(* Block 1: Q-layer sign helpers for Qabs.                       *)
(*   |q| == q when 0 <= q; the two-case disjunction (Set face).  *)
(* ============================================================ *)

Lemma abl9b_ext_abs_eq : forall q : Q, QleT' 0 q -> QeqT (Qabs q) q.
Proof.
  intros q H. apply qeq_imp_qeqT. apply Qabs_pos. apply QleT'_to_Qle. exact H.
Qed.

Lemma abl9b_ext_abs_pm : forall q : Q,
  Or (And (QleT' 0 q) (QeqT (Qabs q) q))
     (And (QleT' q 0) (QeqT (Qabs q) (- q))).
Proof.
  intros q.
  destruct (Qle_bool q 0) eqn:Hd.
  - right. split.
    + apply Qle_to_QleT'.
      apply (proj1 (Qle_bool_iff q 0)). exact Hd.
    + apply qeq_imp_qeqT.
      apply (Qeq_trans (Qabs q) (Qabs (- q))).
      * apply (Qeq_sym _ _). apply Qabs_opp.
      * apply qeqT_imp_qeq. apply abl9b_ext_abs_eq.
        apply Qle_to_QleT'.
        assert (Hq : Qle q 0) by (apply (proj1 (Qle_bool_iff q 0)); exact Hd).
        nra.
  - left. split.
    + apply Qle_to_QleT'.
      assert (Hn : ~ Qle q 0).
      { intro Hc.
        assert (Ht : Qle_bool q 0 = true) by (apply (proj2 (Qle_bool_iff q 0)); exact Hc).
        rewrite Ht in Hd. discriminate Hd. }
      nra.
    + apply abl9b_ext_abs_eq.
      apply Qle_to_QleT'.
      assert (Hn : ~ Qle q 0).
      { intro Hc.
        assert (Ht : Qle_bool q 0 = true) by (apply (proj2 (Qle_bool_iff q 0)); exact Hc).
        rewrite Ht in Hd. discriminate Hd. }
      nra.
Qed.

(* ============================================================ *)
(* Block 1: Qinv Lipschitz on the closed half-domain [3/4,inf).  *)
(*   Chain: inv a - inv b == (b - a) * inv (a * b) (explicit     *)
(*   algebraic identity), then |inv (a*b)| == inv (a*b) and      *)
(*   inv (a*b) <= inv (9/16) == 16/9 via b5n_xinv_le.            *)
(* ============================================================ *)

Lemma abl9b_ext_qinv_lip : forall a b : Q,
  QleT' (3#4) a -> QleT' (3#4) b ->
  QleT' (Qabs (Qinv a - Qinv b)) ((16#9) * Qabs (a - b)).
Proof.
  intros a b Ha Hb.
  assert (Haq : Qle (3#4) a) by (apply QleT'_to_Qle; exact Ha).
  assert (Hbq : Qle (3#4) b) by (apply QleT'_to_Qle; exact Hb).
  assert (Hlt4 : Qlt 0 (3#4)) by (unfold Qlt; simpl; lia).
  assert (Hap : Qlt 0 a) by (apply (Qlt_le_trans 0 (3#4) a); [exact Hlt4 | exact Haq]).
  assert (Hbp : Qlt 0 b) by (apply (Qlt_le_trans 0 (3#4) b); [exact Hlt4 | exact Hbq]).
  assert (Habp : Qlt 0 (a * b)) by (apply (Qmult_lt_0_compat a b); assumption).
  assert (Hza : ~ (a == 0)).
  { intro Hz. assert (Hle0 : Qle a 0) by (apply qeq_le_p; exact Hz).
    assert (Hbad : Qle (3#4) 0) by (apply (Qle_trans (3#4) a 0); [exact Haq | exact Hle0]).
    exact (Qlt_not_eq 0 0 (Qlt_le_trans 0 (3#4) 0 Hlt4 Hbad) (Qeq_refl 0)). }
  assert (Hzb : ~ (b == 0)).
  { intro Hz. assert (Hle0 : Qle b 0) by (apply qeq_le_p; exact Hz).
    assert (Hbad : Qle (3#4) 0) by (apply (Qle_trans (3#4) b 0); [exact Hbq | exact Hle0]).
    exact (Qlt_not_eq 0 0 (Qlt_le_trans 0 (3#4) 0 Hlt4 Hbad) (Qeq_refl 0)). }
  assert (Hzab : ~ (a * b == 0)).
  { intro Hz. rewrite Hz in Habp.
    exact (Qlt_not_eq 0 0 Habp (Qeq_refl 0)). }
  assert (Hia : Qinv a * a == 1) by (rewrite Qmult_comm; apply Qmult_inv_r; exact Hza).
  assert (Hib : Qinv b * b == 1) by (rewrite Qmult_comm; apply Qmult_inv_r; exact Hzb).
  assert (HmDE : a * b * Qinv (a * b) == 1) by (apply Qmult_inv_r; exact Hzab).
  assert (Hs2 : (Qinv a - Qinv b) * (a * b) == b - a).
  { assert (Hfac : (Qinv a - Qinv b) * (a * b)
                   == (Qinv a * a) * b - (Qinv b * b) * a) by ring.
    rewrite Hfac, Hia, Hib. ring. }
  assert (Hsplit : Qinv a - Qinv b == (b - a) * Qinv (a * b)).
  { apply (Qeq_trans _ ((Qinv a - Qinv b) * (a * b) * Qinv (a * b))).
    - assert (Hassoc : (Qinv a - Qinv b) * (a * b) * Qinv (a * b)
                       == (Qinv a - Qinv b) * ((a * b) * Qinv (a * b))) by ring.
      rewrite Hassoc, HmDE. ring.
    - apply (Qeq_sym _ _). rewrite Hs2. reflexivity. }
  apply Qle_to_QleT'.
  assert (Hstep1 : Qabs (Qinv a - Qinv b) == Qabs ((b - a) * Qinv (a * b))).
  { apply Qabs_wd. exact Hsplit. }
  rewrite Hstep1.
  apply (Qle_trans _ (Qmult (Qabs (b - a)) (Qabs (Qinv (a * b)))) _).
  - apply qeq_le_p. apply Qabs_Qmult.
  - apply (Qle_trans _ (Qmult (Qabs (b - a)) (Qinv (a * b))) _).
    + rewrite (Qabs_pos (Qinv (a * b))
                (Qlt_le_weak 0 (Qinv (a * b)) (Qinv_lt_0_compat (a * b) Habp))).
      apply Qle_refl.
    + assert (Habsw : Qabs (b - a) == Qabs (a - b)).
      { assert (He : b - a == - (a - b)) by ring.
        rewrite He. apply Qabs_opp. }
      rewrite Habsw.
      assert (Hinv : Qle (Qinv (a * b)) (16#9)).
      { assert (Ht1 : Qle (1 * Qinv (a * b)) (Qinv (9#16)))
          by (apply QleT'_to_Qle; apply (b5n_xinv_le 1 (a * b) (9#16));
              [exact Habp | unfold Qlt; simpl; lia | nra]).
        apply (Qle_trans _ (1 * Qinv (a * b)) _).
        - apply qeq_le_p. ring.
        - apply (Qle_trans _ (Qinv (9#16)) _).
          + exact Ht1.
          + apply qeq_le_p. reflexivity. }
      assert (Hsw : (16#9) * Qabs (a - b) == Qabs (a - b) * (16#9)) by ring.
      rewrite Hsw.
      rewrite (Qmult_comm (Qabs (a - b)) (Qinv (a * b))).
      rewrite (Qmult_comm (Qabs (a - b)) (16#9)).
      apply (Qmult_le_compat_r (Qinv (a * b)) (16#9) (Qabs (a - b))).
      * exact Hinv.
      * apply Qabs_nonneg.
Qed.

(* ============================================================ *)
(* Block 1: real-layer transport.                                *)
(*   A tail lower bound of 3/4 yields strict positivity with     *)
(*   witness (1/2, ND); the transported shape reads              *)
(*   |inv D - inv E| <= (16/9)|D - E| + sg for any slack sg > 0  *)
(*   (real_le is the Or (real_lt, real_eq) encoding, so the      *)
(*   strict left branch carries the witness (1/2)*sg).           *)
(* ============================================================ *)

Lemma abl9b_ext_dom34_pos : forall D : Real,
  sigT (fun N : nat => forall n : nat, NatLe N n -> QleT' (3#4) (projT1 D n)) ->
  real_lt real_zero D.
Proof.
  intros D HD. destruct HD as [ND HD].
  unfold real_lt. exists (1#2). split.
  - apply Qlt_to_QltT. unfold Qlt. simpl. lia.
  - exists ND. intros n Hn.
    assert (H34 : Qle (3#4) (projT1 D n)) by (apply QleT'_to_Qle; exact (HD n Hn)).
    apply (qltT_eq_compat_r
            (Qminus (projT1 D n) (projT1 real_zero n))
            (projT1 D n) (1#2)).
    + apply qeq_imp_qeqT. cbn [projT1 real_zero]. ring.
    + apply Qlt_to_QltT. nra.
Qed.

Lemma abl9b_ext_inv_lip_real :
  forall (D E : Real)
    (HD34 : sigT (fun N : nat => forall n : nat, NatLe N n -> QleT' (3#4) (projT1 D n)))
    (HE34 : sigT (fun N : nat => forall n : nat, NatLe N n -> QleT' (3#4) (projT1 E n)))
    (sg : Q), QltT 0 sg ->
  real_le (real_abs (real_plus (real_inv_pos D (abl9b_ext_dom34_pos D HD34))
                                (real_opp (real_inv_pos E (abl9b_ext_dom34_pos E HE34)))))
          (real_plus (real_mult (real_const (16#9))
                                (real_abs (real_plus D (real_opp E))))
                     (real_const sg)).
Proof.
  intros D E HD34 HE34 sg Hsg.
  left. unfold real_lt.
  exists ((1#2) * sg). split.
  - apply Qlt_to_QltT.
    apply (Qmult_lt_0_compat (1#2) sg).
    + unfold Qlt. simpl. lia.
    + apply QltT_to_Qlt. exact Hsg.
  - pose proof HD34 as HDc. destruct HDc as [ND HD].
    pose proof HE34 as HEc. destruct HEc as [NE HE].
    destruct (real_inv_proj D (abl9b_ext_dom34_pos D HD34)) as [NDi HDi].
    destruct (real_inv_proj E (abl9b_ext_dom34_pos E HE34)) as [NEi HEi].
    exists (Nat.max (Nat.max ND NE) (Nat.max NDi NEi)). intros n Hn.
    apply NatLe_drop in Hn.
    assert (HnD : NatLe ND n) by (apply NatLe_lift; lia).
    assert (HnE : NatLe NE n) by (apply NatLe_lift; lia).
    assert (HnDi : NatLe NDi n) by (apply NatLe_lift; lia).
    assert (HnEi : NatLe NEi n) by (apply NatLe_lift; lia).
    assert (HL : projT1 (real_abs (real_plus
                      (real_inv_pos D (abl9b_ext_dom34_pos D HD34))
                      (real_opp (real_inv_pos E (abl9b_ext_dom34_pos E HE34))))) n
                 == Qabs (Qinv (projT1 D n) - Qinv (projT1 E n))).
    { rewrite (prj_abs _ n).
      assert (HX : Qabs (projT1 (real_plus
                          (real_inv_pos D (abl9b_ext_dom34_pos D HD34))
                          (real_opp (real_inv_pos E (abl9b_ext_dom34_pos E HE34)))) n)
                   == Qabs (Qinv (projT1 D n) - Qinv (projT1 E n))).
      { apply Qabs_wd.
        rewrite (prj_plus _ _ n). rewrite (prj_opp _ n).
        rewrite (qeqT_imp_qeq _ _ (HDi n HnDi)).
        rewrite (qeqT_imp_qeq _ _ (HEi n HnEi)).
        reflexivity. }
      rewrite HX. reflexivity. }
    assert (HR : projT1 (real_plus
                   (real_mult (real_const (16#9))
                              (real_abs (real_plus D (real_opp E))))
                   (real_const sg)) n
                 == (16#9) * Qabs (projT1 D n - projT1 E n) + sg).
    { rewrite (prj_plus _ _ n). rewrite (prj_mult _ _ n).
      rewrite (prj_const (16#9) n).
      assert (HX : Qabs (projT1 (real_plus D (real_opp E)) n)
                   == Qabs (projT1 D n - projT1 E n)).
      { apply Qabs_wd.
        rewrite (prj_plus D (real_opp E) n). rewrite (prj_opp E n).
        reflexivity. }
      rewrite (prj_abs _ n). rewrite HX.
      reflexivity. }
    apply (qltT_eq_compat_r
            (Qminus (projT1 (real_plus
                       (real_mult (real_const (16#9))
                                  (real_abs (real_plus D (real_opp E))))
                       (real_const sg)) n)
                    (projT1 (real_abs (real_plus
                                (real_inv_pos D (abl9b_ext_dom34_pos D HD34))
                                (real_opp (real_inv_pos E (abl9b_ext_dom34_pos E HE34))))) n))
            ((16#9) * Qabs (projT1 D n - projT1 E n) + sg
             - Qabs (Qinv (projT1 D n) - Qinv (projT1 E n)))
            ((1#2) * sg)).
    + apply qeq_imp_qeqT. rewrite HR, HL. reflexivity.
    + apply Qlt_to_QltT.
      assert (H34D : QleT' (3#4) (projT1 D n)) by exact (HD n HnD).
      assert (H34E : QleT' (3#4) (projT1 E n)) by exact (HE n HnE).
      pose proof (abl9b_ext_qinv_lip (projT1 D n) (projT1 E n) H34D H34E) as HLip.
      assert (HLipq : Qle (Qabs (Qinv (projT1 D n) - Qinv (projT1 E n)))
                          ((16#9) * Qabs (projT1 D n - projT1 E n)))
        by (apply QleT'_to_Qle; exact HLip).
      assert (Hsgq : Qlt 0 sg) by (apply QltT_to_Qlt; exact Hsg).
      nra.
Qed.

(* ============================================================ *)
(* Block 2: clamp 1-Lipschitz, where clamp x := Qmin (Qmax x     *)
(*   (-1)) 1. First the three-point value characterization       *)
(*   (x <= -1 gives -1; -1 <= x <= 1 gives x; 1 <= x gives 1),   *)
(*   then a constructive three-way split on Qle_bool; each leaf  *)
(*   closes by nra; the |a - b| sign case comes from the Set     *)
(*   disjunction helper above.                                   *)
(* ============================================================ *)

Lemma abl9b_ext_le_of_bool_false : forall x y : Q, Qle_bool x y = false -> QleT' y x.
Proof.
  intros x y Hd. apply Qle_to_QleT'.
  assert (Hn : ~ Qle x y).
  { intro Hc.
    assert (Ht : Qle_bool x y = true) by (apply (proj2 (Qle_bool_iff x y)); exact Hc).
    rewrite Ht in Hd. discriminate Hd. }
  nra.
Qed.

Lemma abl9b_ext_ge_of_bool_false : forall x : Q, Qle_bool x (-1) = false -> QleT' (-1) x.
Proof.
  intros x Hd. exact (abl9b_ext_le_of_bool_false x (-1) Hd).
Qed.

Lemma abl9b_ext_clamp_lip : forall a b : Q,
  QleT' (Qabs (Qmin (Qmax a (-1)) 1 - Qmin (Qmax b (-1)) 1)) (Qabs (a - b)).
Proof.
  intros a b.
  apply Qle_to_QleT'.
  assert (Hvalm : forall x : Q, Qle x (-1) -> Qmin (Qmax x (-1)) 1 == (-1)).
  { intros x Hx. rewrite (Q.max_r x (-1) Hx).
    apply Q.min_l. unfold Qle. simpl. lia. }
  assert (Hval0 : forall x : Q, Qle (-1) x -> Qle x 1 -> Qmin (Qmax x (-1)) 1 == x).
  { intros x H1 H2. rewrite (Q.max_l x (-1) H1). apply Q.min_l. exact H2. }
  assert (Hvalp : forall x : Q, Qle 1 x -> Qmin (Qmax x (-1)) 1 == 1).
  { intros x Hx. rewrite (Q.max_l x (-1)).
    - apply Q.min_r. exact Hx.
    - nra. }
  assert (Hnn : Qle 0 (Qabs (a - b))) by apply Qabs_nonneg.
  (* constructive three-way split on Qle_bool; value congruences are
     built with Qabs_wd (the only way to act under Qabs here) and applied
     on the Qle face; each leaf closes linearly by nra *)
  destruct (Qle_bool a (-1)) eqn:Ha1.
  - (* branch A: a <= -1, clamp a == -1 *)
    assert (Hqa : Qle a (-1)) by (apply (proj1 (Qle_bool_iff a (-1))); exact Ha1).
    assert (Hca : Qabs (Qmin (Qmax a (-1)) 1 - Qmin (Qmax b (-1)) 1)
                  == Qabs ((-1) - Qmin (Qmax b (-1)) 1)).
    { apply Qabs_wd. rewrite (Hvalm a Hqa). reflexivity. }
    rewrite Hca.
    destruct (Qle_bool b (-1)) eqn:Hb1.
    + assert (Hqb : Qle b (-1)) by (apply (proj1 (Qle_bool_iff b (-1))); exact Hb1).
      assert (Hcb : Qabs ((-1) - Qmin (Qmax b (-1)) 1) == Qabs ((-1) - (-1))).
      { apply Qabs_wd. rewrite (Hvalm b Hqb). reflexivity. }
      rewrite Hcb.
      assert (H0 : Qabs ((-1) - (-1)) == 0)
        by (apply Qabs_pos; unfold Qle; simpl; lia).
      rewrite H0. exact Hnn.
    + assert (Hqgb : Qle (-1) b) by (apply QleT'_to_Qle; apply abl9b_ext_ge_of_bool_false; exact Hb1).
      destruct (Qle_bool 1 b) eqn:Hb2.
      * assert (Hqbp : Qle 1 b) by (apply (proj1 (Qle_bool_iff 1 b)); exact Hb2).
        assert (Hcb : Qabs ((-1) - Qmin (Qmax b (-1)) 1) == Qabs ((-1) - 1)).
        { apply Qabs_wd. rewrite (Hvalp b Hqbp). reflexivity. }
        rewrite Hcb.
        assert (Hc2 : Qabs ((-1) - 1) == - ((-1) - 1)).
        { apply Qabs_neg. unfold Qle. simpl. lia. }
        rewrite Hc2.
        destruct (abl9b_ext_abs_pm (a - b)) as [[Hs He] | [Hs He]];
          [ assert (Hsq : Qle 0 (a - b)) by (apply QleT'_to_Qle; exact Hs)
          | assert (Hsq : Qle (a - b) 0) by (apply QleT'_to_Qle; exact Hs) ];
          rewrite (qeqT_imp_qeq _ _ He); nra.
      * assert (Hqbl : Qle b 1) by (apply QleT'_to_Qle; apply abl9b_ext_le_of_bool_false; exact Hb2).
        assert (Hcb : Qabs ((-1) - Qmin (Qmax b (-1)) 1) == Qabs ((-1) - b)).
        { apply Qabs_wd. rewrite (Hval0 b Hqgb Hqbl). reflexivity. }
        rewrite Hcb.
        assert (Hc2 : Qabs ((-1) - b) == - ((-1) - b)).
        { apply Qabs_neg. nra. }
        rewrite Hc2.
        destruct (abl9b_ext_abs_pm (a - b)) as [[Hs He] | [Hs He]];
          [ assert (Hsq : Qle 0 (a - b)) by (apply QleT'_to_Qle; exact Hs)
          | assert (Hsq : Qle (a - b) 0) by (apply QleT'_to_Qle; exact Hs) ];
          rewrite (qeqT_imp_qeq _ _ He); nra.
  - destruct (Qle_bool 1 a) eqn:Ha2.
    + (* branch B: 1 <= a, clamp a == 1 *)
      assert (Hqap : Qle 1 a) by (apply (proj1 (Qle_bool_iff 1 a)); exact Ha2).
      assert (Hca : Qabs (Qmin (Qmax a (-1)) 1 - Qmin (Qmax b (-1)) 1)
                    == Qabs (1 - Qmin (Qmax b (-1)) 1)).
      { apply Qabs_wd. rewrite (Hvalp a Hqap). reflexivity. }
      rewrite Hca.
      destruct (Qle_bool b (-1)) eqn:Hb1.
      * assert (Hqb : Qle b (-1)) by (apply (proj1 (Qle_bool_iff b (-1))); exact Hb1).
        assert (Hcb : Qabs (1 - Qmin (Qmax b (-1)) 1) == Qabs (1 - (-1))).
        { apply Qabs_wd. rewrite (Hvalm b Hqb). reflexivity. }
        rewrite Hcb.
        assert (Hc2 : Qabs (1 - (-1)) == (1 - (-1))%Q).
        { apply Qabs_pos. unfold Qle. simpl. lia. }
        rewrite Hc2.
        destruct (abl9b_ext_abs_pm (a - b)) as [[Hs He] | [Hs He]];
          [ assert (Hsq : Qle 0 (a - b)) by (apply QleT'_to_Qle; exact Hs)
          | assert (Hsq : Qle (a - b) 0) by (apply QleT'_to_Qle; exact Hs) ];
          rewrite (qeqT_imp_qeq _ _ He); nra.
      * assert (Hqgb : Qle (-1) b) by (apply QleT'_to_Qle; apply abl9b_ext_ge_of_bool_false; exact Hb1).
        destruct (Qle_bool 1 b) eqn:Hb2.
        -- assert (Hqbp : Qle 1 b) by (apply (proj1 (Qle_bool_iff 1 b)); exact Hb2).
           assert (Hcb : Qabs (1 - Qmin (Qmax b (-1)) 1) == Qabs (1 - 1)).
           { apply Qabs_wd. rewrite (Hvalp b Hqbp). reflexivity. }
           rewrite Hcb.
           assert (Hc2 : Qabs (1 - 1) == 0).
           { apply Qabs_pos. unfold Qle. simpl. lia. }
           rewrite Hc2. exact Hnn.
        -- assert (Hqbl : Qle b 1) by (apply QleT'_to_Qle; apply abl9b_ext_le_of_bool_false; exact Hb2).
           assert (Hcb : Qabs (1 - Qmin (Qmax b (-1)) 1) == Qabs (1 - b)).
           { apply Qabs_wd. rewrite (Hval0 b Hqgb Hqbl). reflexivity. }
           rewrite Hcb.
           assert (Hc2 : Qabs (1 - b) == (1 - b)%Q).
           { apply Qabs_pos. nra. }
           rewrite Hc2.
           destruct (abl9b_ext_abs_pm (a - b)) as [[Hs He] | [Hs He]];
             [ assert (Hsq : Qle 0 (a - b)) by (apply QleT'_to_Qle; exact Hs)
             | assert (Hsq : Qle (a - b) 0) by (apply QleT'_to_Qle; exact Hs) ];
           rewrite (qeqT_imp_qeq _ _ He); nra.
    + (* branch C: -1 <= a <= 1, clamp a == a *)
      assert (Hqal : Qle a 1) by (apply QleT'_to_Qle; apply abl9b_ext_le_of_bool_false; exact Ha2).
      assert (Hqga : Qle (-1) a) by (apply QleT'_to_Qle; apply abl9b_ext_ge_of_bool_false; exact Ha1).
      assert (Hca : Qabs (Qmin (Qmax a (-1)) 1 - Qmin (Qmax b (-1)) 1)
                    == Qabs (a - Qmin (Qmax b (-1)) 1)).
      { apply Qabs_wd. rewrite (Hval0 a Hqga Hqal). reflexivity. }
      rewrite Hca.
      destruct (Qle_bool b (-1)) eqn:Hb1.
      * assert (Hqb : Qle b (-1)) by (apply (proj1 (Qle_bool_iff b (-1))); exact Hb1).
        assert (Hcb : Qabs (a - Qmin (Qmax b (-1)) 1) == Qabs (a - (-1))).
        { apply Qabs_wd. rewrite (Hvalm b Hqb). reflexivity. }
        rewrite Hcb.
        assert (Hc2 : Qabs (a - (-1)) == (a - (-1))%Q).
        { apply Qabs_pos. nra. }
        rewrite Hc2.
        destruct (abl9b_ext_abs_pm (a - b)) as [[Hs He] | [Hs He]];
          [ assert (Hsq : Qle 0 (a - b)) by (apply QleT'_to_Qle; exact Hs)
          | assert (Hsq : Qle (a - b) 0) by (apply QleT'_to_Qle; exact Hs) ];
          rewrite (qeqT_imp_qeq _ _ He); nra.
      * assert (Hqgb : Qle (-1) b) by (apply QleT'_to_Qle; apply abl9b_ext_ge_of_bool_false; exact Hb1).
        destruct (Qle_bool 1 b) eqn:Hb2.
        -- assert (Hqbp : Qle 1 b) by (apply (proj1 (Qle_bool_iff 1 b)); exact Hb2).
           assert (Hcb : Qabs (a - Qmin (Qmax b (-1)) 1) == Qabs (a - 1)).
           { apply Qabs_wd. rewrite (Hvalp b Hqbp). reflexivity. }
           rewrite Hcb.
           assert (Hc2 : Qabs (a - 1) == - (a - 1)).
           { apply Qabs_neg. nra. }
           rewrite Hc2.
           destruct (abl9b_ext_abs_pm (a - b)) as [[Hs He] | [Hs He]];
             [ assert (Hsq : Qle 0 (a - b)) by (apply QleT'_to_Qle; exact Hs)
             | assert (Hsq : Qle (a - b) 0) by (apply QleT'_to_Qle; exact Hs) ];
           rewrite (qeqT_imp_qeq _ _ He); nra.
        -- assert (Hqbl : Qle b 1) by (apply QleT'_to_Qle; apply abl9b_ext_le_of_bool_false; exact Hb2).
           assert (Hcb : Qabs (a - Qmin (Qmax b (-1)) 1) == Qabs (a - b)).
           { apply Qabs_wd. rewrite (Hval0 b Hqgb Hqbl). reflexivity. }
           rewrite Hcb.
           apply Qle_refl.
Qed.

(* ============================================================ *)
(* Block 3: scaling algebra.                                     *)
(*   k_m := 1 - 1/m (division spelled over the nat cast, as in   *)
(*   S11). Rate identity k^2 - 1 == (k - 1)(k + 1), |k - 1| ==   *)
(*   1/m, |k + 1| <= 2, hence |k^2 u x - u x| <= 2*(1/m) with    *)
(*   the rate written in product form so every closing goal      *)
(*   stays linear in the division atom.                          *)
(* ============================================================ *)

Definition abl9b_ext_km (m : nat) : Q :=
  (1%Q - 1 / ((Z.of_nat m)%Z # 1)%Q)%Q.

Lemma abl9b_ext_km_pos : forall m : nat, NatLe 1 m ->
  QleT' 0 (1 / ((Z.of_nat m)%Z # 1)%Q).
Proof.
  intros m Hm1.
  assert (Hn1 : (1 <= m)%nat) by (apply (NatLe_drop 1 m); exact Hm1).
  assert (Hzm : (1 <= Z.of_nat m)%Z) by lia.
  assert (Hpos : Qlt 0 ((Z.of_nat m)%Z # 1)%Q) by (unfold Qlt; simpl; lia).
  unfold Qdiv.
  apply Qle_to_QleT'.
  apply (Qmult_le_0_compat 1 (Qinv ((Z.of_nat m)%Z # 1)%Q)).
  - unfold Qle. simpl. lia.
  - apply Qlt_le_weak. apply Qinv_lt_0_compat. exact Hpos.
Qed.

Lemma abl9b_ext_km_le1 : forall m : nat, NatLe 1 m ->
  QleT' (1 / ((Z.of_nat m)%Z # 1)%Q) 1.
Proof.
  intros m Hm1.
  assert (Hn1 : (1 <= m)%nat) by (apply (NatLe_drop 1 m); exact Hm1).
  assert (Hzm : (1 <= Z.of_nat m)%Z) by lia.
  assert (Hpos : Qlt 0 ((Z.of_nat m)%Z # 1)%Q) by (unfold Qlt; simpl; lia).
  unfold Qdiv.
  apply Qle_to_QleT'.
  apply (Qle_trans _ (Qinv 1) _).
  - apply QleT'_to_Qle.
    apply (b5n_xinv_le 1 ((Z.of_nat m)%Z # 1)%Q 1);
      [exact Hpos | unfold Qlt; simpl; lia | unfold Qle; simpl; lia].
  - apply qeq_le_p. reflexivity.
Qed.

Lemma abl9b_ext_scaled_bnd : forall (m : nat) (xq : Q),
  NatLe 1 m -> QleT' (Qabs xq) 1 -> QleT' (Qabs (abl9b_ext_km m * xq)) 1.
Proof.
  intros m xq Hm1 Hx.
  pose proof (QleT'_to_Qle _ _ (abl9b_ext_km_pos m Hm1)) as Hqz.
  pose proof (QleT'_to_Qle _ _ (abl9b_ext_km_le1 m Hm1)) as Hq2.
  assert (Hkm0 : Qle 0 (abl9b_ext_km m)) by (unfold abl9b_ext_km; nra).
  assert (Hkm1 : Qle (abl9b_ext_km m) 1) by (unfold abl9b_ext_km; nra).
  apply Qle_to_QleT'.
  rewrite Qabs_Qmult.
  rewrite (Qabs_pos (abl9b_ext_km m) Hkm0).
  apply (Qle_trans _ (Qmult 1 (Qabs xq)) _).
  - apply (Qmult_le_compat_r (abl9b_ext_km m) 1 (Qabs xq));
      [exact Hkm1 | apply Qabs_nonneg].
  - rewrite (Qmult_comm 1 (Qabs xq)).
    apply (Qmult_le_compat_r (Qabs xq) 1 1);
      [apply QleT'_to_Qle; exact Hx | unfold Qle; simpl; lia].
Qed.

Lemma abl9b_ext_scale_rate : forall (m : nat) (xq uq : Q),
  NatLe 1 m -> QleT' (Qabs xq) 1 -> QleT' (Qabs uq) 1 ->
  QleT' (Qabs (abl9b_ext_km m * (abl9b_ext_km m * (uq * xq)) - uq * xq))
        (2 * (1 / ((Z.of_nat m)%Z # 1)%Q)).
Proof.
  intros m xq uq Hm1 Hx Hu.
  pose proof (QleT'_to_Qle _ _ (abl9b_ext_km_pos m Hm1)) as Hqz.
  pose proof (QleT'_to_Qle _ _ (abl9b_ext_km_le1 m Hm1)) as Hq2.
  assert (Hkm0 : Qle 0 (abl9b_ext_km m)) by (unfold abl9b_ext_km; nra).
  assert (Hk1 : Qabs (abl9b_ext_km m - 1) == (1 / ((Z.of_nat m)%Z # 1)%Q)).
  { assert (He : abl9b_ext_km m - 1 == - (1 / ((Z.of_nat m)%Z # 1)%Q))
      by (unfold abl9b_ext_km; ring).
    rewrite He. rewrite Qabs_opp.
    apply qeqT_imp_qeq. apply abl9b_ext_abs_eq.
    apply Qle_to_QleT'. exact Hqz. }
  assert (Hk2 : Qle (Qabs (abl9b_ext_km m + 1)) 2).
  { assert (Hkpos : Qle 0 (abl9b_ext_km m + 1)) by (unfold abl9b_ext_km; nra).
    rewrite (Qabs_pos (abl9b_ext_km m + 1) Hkpos).
    unfold abl9b_ext_km. nra. }
  assert (Hux : Qle (Qabs (uq * xq)) 1).
  { rewrite Qabs_Qmult.
    apply (Qle_trans _ (Qmult (Qabs uq) 1) _).
    - rewrite (Qmult_comm (Qabs uq) (Qabs xq)).
      rewrite (Qmult_comm (Qabs uq) 1).
      apply (Qmult_le_compat_r (Qabs xq) 1 (Qabs uq));
        [apply QleT'_to_Qle; exact Hx | apply Qabs_nonneg].
    - apply (Qmult_le_compat_r (Qabs uq) 1 1);
        [apply QleT'_to_Qle; exact Hu | unfold Qle; simpl; lia]. }
  apply Qle_to_QleT'.
  assert (Halg : abl9b_ext_km m * (abl9b_ext_km m * (uq * xq)) - uq * xq
                 == (abl9b_ext_km m - 1)
                    * ((abl9b_ext_km m + 1) * (uq * xq))) by ring.
  assert (Habs0 : Qabs (abl9b_ext_km m * (abl9b_ext_km m * (uq * xq)) - uq * xq)
                  == Qabs ((abl9b_ext_km m - 1)
                           * ((abl9b_ext_km m + 1) * (uq * xq)))).
  { apply Qabs_wd. exact Halg. }
  rewrite Habs0, Qabs_Qmult, Qabs_Qmult, Hk1.
  apply (Qle_trans _ (Qmult (1 / ((Z.of_nat m)%Z # 1)%Q)
                            (Qmult 2 (Qabs (uq * xq)))) _).
  - rewrite (Qmult_comm (1 / ((Z.of_nat m)%Z # 1)%Q)
              (Qmult (Qabs (abl9b_ext_km m + 1)) (Qabs (uq * xq)))).
    rewrite (Qmult_comm (1 / ((Z.of_nat m)%Z # 1)%Q)
              (Qmult 2 (Qabs (uq * xq)))).
    apply (Qmult_le_compat_r
             (Qmult (Qabs (abl9b_ext_km m + 1)) (Qabs (uq * xq)))
             (Qmult 2 (Qabs (uq * xq)))
             (1 / ((Z.of_nat m)%Z # 1)%Q)).
    + apply (Qmult_le_compat_r (Qabs (abl9b_ext_km m + 1)) 2 (Qabs (uq * xq)));
        [exact Hk2 | apply Qabs_nonneg].
    + exact Hqz.
  - rewrite (Qmult_comm (1 / ((Z.of_nat m)%Z # 1)%Q)
              (Qmult 2 (Qabs (uq * xq)))).
    apply (Qle_trans _ (Qmult (Qmult 2 1) (1 / ((Z.of_nat m)%Z # 1)%Q)) _).
    + apply (Qmult_le_compat_r (Qmult 2 (Qabs (uq * xq))) (Qmult 2 1)
             (1 / ((Z.of_nat m)%Z # 1)%Q)).
      * rewrite (Qmult_comm 2 (Qabs (uq * xq))).
        rewrite (Qmult_comm 2 1).
        apply (Qmult_le_compat_r (Qabs (uq * xq)) 1 2);
          [exact Hux | unfold Qle; simpl; lia].
      * exact Hqz.
    + apply qeq_le_p. ring.
Qed.

(* ============================================================ *)
(* Block 4: three-term eps closure skeleton (real_eq semantics). *)
(*   The convergence certificate abl9b_ext_cv states Y_m -> Y    *)
(*   coordinatewise with a double index (m >= m0 and n >= N);     *)
(*   abl9b_ext_lk bounds |Y_m - Z_m| <= delta_m pointwise;        *)
(*   abl9b_ext_dm0 states delta_m -> 0. The skeleton theorem      *)
(*   chains the three-point triangle with the explicit witness    *)
(*   (indices picked per eps), no case split anywhere.            *)
(* ============================================================ *)

Definition abl9b_ext_cv (Y : Real) (Ym : nat -> Real) : Set :=
  forall eps : Q, QltT 0 eps ->
    sigT (fun m0 : nat => sigT (fun N : nat =>
      forall m n : nat, NatLe m0 m -> NatLe N n ->
        QltT (Qabs (projT1 (Ym m) n - projT1 Y n)) eps)).

Definition abl9b_ext_lk (Ym Zm : nat -> Real) (dm : nat -> Q) : Set :=
  forall m n : nat,
    QleT' (Qabs (projT1 (Ym m) n - projT1 (Zm m) n)) (dm m).

Definition abl9b_ext_dm0 (dm : nat -> Q) : Set :=
  forall eps : Q, QltT 0 eps ->
    sigT (fun m0 : nat => forall m : nat, NatLe m0 m -> QleT' (dm m) eps).

Lemma abl9b_ext_threeterm : forall (Y Z : Real) (Ym Zm : nat -> Real)
  (dm : nat -> Q),
  abl9b_ext_cv Y Ym -> abl9b_ext_cv Z Zm ->
  abl9b_ext_lk Ym Zm dm -> abl9b_ext_dm0 dm ->
  real_eq Y Z.
Proof.
  intros Y Z Ym Zm dm HcvY HcvZ Hlk Hdm0 eps Heps.
  pose (t := eps / 3).
  assert (H3 : QltT 0 t) by (apply (qltT_div_pos eps 3 Heps qltT_0_3)).
  destruct (Hdm0 t H3) as [md Hdm].
  destruct (HcvY t H3) as [mY [NY HcvY']].
  destruct (HcvZ t H3) as [mZ [NZ HcvZ']].
  exists (Nat.max NY NZ). intros n Hn.
  pose proof (NatLe_drop (Nat.max NY NZ) n Hn) as Hnle.
  assert (HnY : NatLe NY n) by (apply NatLe_lift; lia).
  assert (HnZ : NatLe NZ n) by (apply NatLe_lift; lia).
  set (M := Nat.max md (Nat.max mY mZ)).
  assert (Hmd : NatLe md M) by (apply NatLe_lift; lia).
  assert (HmY : NatLe mY M) by (apply NatLe_lift; lia).
  assert (HmZ : NatLe mZ M) by (apply NatLe_lift; lia).
  pose proof (Hdm M Hmd) as Hd.
  pose proof (HcvY' M n HmY HnY) as HY.
  pose proof (HcvZ' M n HmZ HnZ) as HZ.
  pose proof (Hlk M n) as HLK.
  apply Qlt_to_QltT.
  (* three-point triangle: |y - z| <= |ym - y| + (|ym - zm| + |zm - z|);
     the congruence is built at the Qabs level (Qabs_wd) and applied on
     the Qle face, since the Qlt goal admits no setoid rewriting *)
  apply (Qle_lt_trans (Qabs (projT1 Y n - projT1 Z n))
                      (Qabs (projT1 (Ym M) n - projT1 Y n)
                       + Qabs ((projT1 (Ym M) n - projT1 (Zm M) n)
                               + (projT1 (Zm M) n - projT1 Z n)))
                      eps).
  - assert (Habs : Qabs (projT1 Y n - projT1 Z n)
                   == Qabs (- (projT1 (Ym M) n - projT1 Y n)
                            + ((projT1 (Ym M) n - projT1 (Zm M) n)
                               + (projT1 (Zm M) n - projT1 Z n)))).
    { apply Qabs_wd. ring. }
    rewrite Habs.
    pose proof (Qabs_triangle (- (projT1 (Ym M) n - projT1 Y n))
                ((projT1 (Ym M) n - projT1 (Zm M) n)
                 + (projT1 (Zm M) n - projT1 Z n))) as Htri1.
    rewrite Qabs_opp in Htri1.
    exact Htri1.
  - apply (Qle_lt_trans _
             (Qabs (projT1 (Ym M) n - projT1 Y n)
              + (Qabs (projT1 (Ym M) n - projT1 (Zm M) n)
                 + Qabs (projT1 (Zm M) n - projT1 Z n))) _).
    + apply Qplus_le_compat; [apply Qle_refl | apply Qabs_triangle].
    + pose proof (QltT_to_Qlt _ _ HY) as HYq.
      pose proof (QltT_to_Qlt _ _ HZ) as HZq.
      pose proof (QleT'_to_Qle _ _ HLK) as HLKq.
      pose proof (QleT'_to_Qle _ _ Hd) as Hdq.
      assert (Hs : Qle (t + (t + t)) eps)
        by (apply qeq_le_p; apply qeqT_imp_qeq; exact (atan_third_sum eps)).
      nra.
Qed.

(* Explicit rate certificate delta_m := C * (1/m): the whole chain
   is non-strict, C/m <= C/(N+2) <= C*(eps/(C+1)) <= eps, with the
   ratio C/(C+1) <= 1; no case split (the one strictness gap is
   closed by a constructive Nat.eq_dec disjunction). *)
Lemma abl9b_ext_dm_rate : forall C : Q, QleT' 0 C ->
  abl9b_ext_dm0 (fun m : nat => C * (1 / ((Z.of_nat m)%Z # 1)%Q)).
Proof.
  intros C HC eps Heps.
  assert (HC0 : Qle 0 C) by (apply QleT'_to_Qle; exact HC).
  assert (HCp : Qlt 0 (C + 1)) by nra.
  assert (HdivT : QltT 0 (eps / (C + 1)))
    by (apply (qltT_div_pos eps (C + 1));
        [exact Heps | apply Qlt_to_QltT; exact HCp]).
  destruct (q_arch_inv (eps / (C + 1)) HdivT) as [N HN].
  exists (N + 2)%nat. intros m Hm.
  assert (Hm2 : (N + 2 <= m)%nat) by (apply (NatLe_drop (N + 2) m); exact Hm).
  assert (Hinv : Qle (1 / ((Z.of_nat m)%Z # 1)%Q)
                     (1 / (Z.of_nat (N + 2) # 1))).
  { assert (HaDm : Qlt 0 ((Z.of_nat m)%Z # 1)%Q) by (unfold Qlt; simpl; lia).
    assert (HaDN : Qlt 0 ((Z.of_nat (N + 2)) # 1)) by (unfold Qlt; simpl; lia).
    (* reciprocal antitone core: for m >= N+2 the equality case is
       trivial and the strict case goes through Qinv_lt_contravar
       (p < q gives /q < /p); the strict gap is supplied by the
       constructive Nat.eq_dec disjunction. *)
    assert (Hcore : Qle (Qinv ((Z.of_nat m)%Z # 1)%Q)
                        (Qinv (Z.of_nat (N + 2) # 1))).
    { destruct (Nat.eq_dec (N + 2) m) as [Heq | Hne].
      - rewrite Heq. apply Qle_refl.
      - assert (Hlt : (N + 2 < m)%nat) by lia.
        apply Qlt_le_weak.
        apply (proj1 (Qinv_lt_contravar ((Z.of_nat (N + 2)) # 1)
                  ((Z.of_nat m)%Z # 1)%Q HaDN HaDm)).
        unfold Qlt. simpl. lia. }
    apply (Qle_trans _ (Qinv ((Z.of_nat m)%Z # 1)%Q) _).
    - apply qeq_le_p. unfold Qdiv. ring.
    - apply (Qle_trans _ (Qinv (Z.of_nat (N + 2) # 1)) _).
      + exact Hcore.
      + apply qeq_le_p. unfold Qdiv. ring. }
  assert (Hs1 : Qle (C * (1 / ((Z.of_nat m)%Z # 1)%Q))
                    (C * (1 / (Z.of_nat (N + 2) # 1)))).
  { rewrite (Qmult_comm C (1 / ((Z.of_nat m)%Z # 1)%Q)).
    rewrite (Qmult_comm C (1 / (Z.of_nat (N + 2) # 1))).
    apply (Qmult_le_compat_r (1 / ((Z.of_nat m)%Z # 1)%Q)
                             (1 / (Z.of_nat (N + 2) # 1)) C);
      [exact Hinv | exact HC0]. }
  assert (Hs2 : Qle (C * (1 / (Z.of_nat (N + 2) # 1)))
                    (C * (eps / (C + 1)))).
  { rewrite (Qmult_comm C (1 / (Z.of_nat (N + 2) # 1))).
    rewrite (Qmult_comm C (eps / (C + 1))).
    apply (Qmult_le_compat_r (1 / (Z.of_nat (N + 2) # 1))
                             (eps / (C + 1)) C);
      [apply (Qlt_le_weak (1 / (Z.of_nat (N + 2) # 1)) (eps / (C + 1)));
       exact (QltT_to_Qlt _ _ HN) | exact HC0]. }
  assert (HCle : Qle C (C + 1)) by nra.
  assert (Heps0 : Qle 0 eps) by (apply (Qlt_le_weak 0 eps); apply QltT_to_Qlt; exact Heps).
  assert (Hu0 : Qle 0 (Qinv (C + 1)))
    by (apply (Qlt_le_weak 0 (Qinv (C + 1)));
        apply (Qinv_lt_0_compat (C + 1)); exact HCp).
  (* ratio anchor: C * u <= 1 for u := Qinv (C + 1). The identity
     (C+1)*u == 1 is Qmult_inv_r (u is an atom, not a ring equation
     step); then cross-multiply C <= C+1. *)
  assert (Hzcp : ~ ((C + 1) == 0)).
  { intro Hz. rewrite Hz in HCp.
    exact (Qlt_not_eq 0 0 HCp (Qeq_refl 0)). }
  assert (Hcr : (C + 1) * Qinv (C + 1) == 1) by (apply Qmult_inv_r; exact Hzcp).
  assert (Hratio : Qle (C * Qinv (C + 1)) 1).
  { apply (Qle_trans _ ((C + 1) * Qinv (C + 1)) _).
    - apply (Qmult_le_compat_r C (C + 1) (Qinv (C + 1)));
        [exact HCle | exact Hu0].
    - apply qeq_le_p. rewrite Hcr. reflexivity. }
  assert (Hs3a : Qle (C * Qinv (C + 1) * eps) eps).
  { apply (Qle_trans _ (1 * eps) _).
    - apply (Qmult_le_compat_r (C * Qinv (C + 1)) 1 eps);
        [exact Hratio | exact Heps0].
    - apply qeq_le_p. ring. }
  (* final assembly: LHS is C * (1/(m#1)); chain Hs1 -> Hs2 -> the
     ratio anchor; eps/(C+1) and eps * Qinv (C+1) are definitionally
     interchangeable via qeq_le_p + unfold Qdiv + ring. *)
  apply Qle_to_QleT'.
  apply (Qle_trans _ (C * (1 / (Z.of_nat (N + 2) # 1))) _).
  - exact Hs1.
  - apply (Qle_trans _ (C * (eps / (C + 1))) _).
    + exact Hs2.
    + apply (Qle_trans _ (C * Qinv (C + 1) * eps) _).
      * apply qeq_le_p. unfold Qdiv. ring.
      * exact Hs3a.
Qed.

(* ============================================================ *)
(* Block 4: LHS-side b5b_ap_uniform instantiation: the scaled    *)
(*   family LHS_m -> LHS. LHS := arctan(x+h) - arctan(x) (with   *)
(*   the pointwise cw_unit certificates); LHS_m has the same     *)
(*   shape at (k_m*(x+h), k_m*x) with k_m := abl9b_ext_km (S m). *)
(*   Coordinatewise |LHS_n - (LHS_m)_n| <= |S_n a - S_n k a| +   *)
(*   |S_n k x - S_n x|, each half closed by b5b_ap_uniform at    *)
(*   eps/2; 1/(S m) <= d0 is read off q_arch_inv through the     *)
(*   antitone reciprocal (b5n_xinv_le).                          *)
(* ============================================================ *)

Lemma abl9b_ext_scx_proj : forall (k : Q) (x : Real) (n : nat),
  QeqT (projT1 (real_mult (real_const k) x) n) (k * projT1 x n).
Proof.
  intros k x n. apply qeq_imp_qeqT.
  rewrite (prj_mult (real_const k) x n).
  rewrite (prj_const k n).
  reflexivity.
Qed.

Lemma abl9b_ext_km_cwu : forall (m : nat) (x : Real) (Hx : cw_unit x),
  cw_unit (real_mult (real_const (abl9b_ext_km (Datatypes.S m))) x).
Proof.
  intros m x Hx n.
  (* the Qabs congruence is built with Qabs_wd and applied on the Qle
     face; the scaled-bound lemma then closes (QleT' face converted) *)
  apply Qle_to_QleT'.
  assert (Hcf : Qabs (projT1 (real_mult (real_const (abl9b_ext_km (Datatypes.S m))) x) n)
                == Qabs (abl9b_ext_km (Datatypes.S m) * projT1 x n)).
  { apply Qabs_wd. apply qeqT_imp_qeq. apply abl9b_ext_scx_proj. }
  rewrite Hcf.
  assert (Hm1 : NatLe 1 (Datatypes.S m)) by (apply NatLe_lift; lia).
  exact (QleT'_to_Qle _ _ (abl9b_ext_scaled_bnd (Datatypes.S m) (projT1 x n) Hm1 (Hx n))).
Qed.

Lemma abl9b_ext_kmdiff_bnd : forall (m : nat) (z d0 : Q),
  QleT' (Qabs z) 1 ->
  Qle (1 / ((Z.of_nat (Datatypes.S m))%Z # 1)%Q) d0 ->
  QleT' (Qabs (z - abl9b_ext_km (Datatypes.S m) * z)) d0.
Proof.
  intros m z d0 Hz Hq.
  assert (Hm1 : NatLe 1 (Datatypes.S m)) by (apply NatLe_lift; lia).
  assert (Hq0 : Qle 0 (1 / ((Z.of_nat (Datatypes.S m))%Z # 1)%Q))
    by (apply QleT'_to_Qle; apply abl9b_ext_km_pos; exact Hm1).
  assert (He : z - abl9b_ext_km (Datatypes.S m) * z
               == (1 / ((Z.of_nat (Datatypes.S m))%Z # 1)%Q) * z)
    by (unfold abl9b_ext_km; ring).
  apply Qle_to_QleT'.
  assert (Habs : Qabs (z - abl9b_ext_km (Datatypes.S m) * z)
                 == Qabs ((1 / ((Z.of_nat (Datatypes.S m))%Z # 1)%Q) * z)).
  { apply Qabs_wd. exact He. }
  rewrite Habs, Qabs_Qmult.
  rewrite (Qabs_pos (1 / ((Z.of_nat (Datatypes.S m))%Z # 1)%Q) Hq0).
  apply (Qle_trans _ (Qmult (1 / ((Z.of_nat (Datatypes.S m))%Z # 1)%Q) 1) _).
  - rewrite (Qmult_comm (1 / ((Z.of_nat (Datatypes.S m))%Z # 1)%Q) (Qabs z)).
    rewrite (Qmult_comm (1 / ((Z.of_nat (Datatypes.S m))%Z # 1)%Q) 1).
    apply (Qmult_le_compat_r (Qabs z) 1
             (1 / ((Z.of_nat (Datatypes.S m))%Z # 1)%Q));
      [apply QleT'_to_Qle; exact Hz | exact Hq0].
  - apply (Qle_trans _ (1 / ((Z.of_nat (Datatypes.S m))%Z # 1)%Q) _).
    + apply qeq_le_p. ring.
    + exact Hq.
Qed.

Definition abl9b_ext_lhs_pt (x hx : Real) (Hx : cw_unit x)
  (Hxh : cw_unit (real_plus x hx)) : Real :=
  real_plus (cauchy_real_arctan (real_plus x hx) Hxh)
            (real_opp (cauchy_real_arctan x Hx)).

Definition abl9b_ext_lhs_sm (m : nat) (x hx : Real)
  (Hx : cw_unit x) (Hxh : cw_unit (real_plus x hx)) : Real :=
  real_plus
    (cauchy_real_arctan
       (real_mult (real_const (abl9b_ext_km (Datatypes.S m)))
                  (real_plus x hx))
       (abl9b_ext_km_cwu m (real_plus x hx) Hxh))
    (real_opp
       (cauchy_real_arctan
          (real_mult (real_const (abl9b_ext_km (Datatypes.S m))) x)
          (abl9b_ext_km_cwu m x Hx))).

Lemma abl9b_ext_lhs_conv : forall (x hx : Real) (Hx : cw_unit x)
  (Hxh : cw_unit (real_plus x hx)),
  abl9b_ext_cv (abl9b_ext_lhs_pt x hx Hx Hxh)
               (fun m : nat => abl9b_ext_lhs_sm m x hx Hx Hxh).
Proof.
  intros x hx Hx Hxh eps Heps.
  assert (H2q : Qlt 0 (eps / 2)).
  { unfold Qdiv. apply (Qmult_lt_0_compat eps (Qinv 2)).
    - apply QltT_to_Qlt. exact Heps.
    - apply Qinv_lt_0_compat. unfold Qlt. simpl. lia. }
  destruct (b5b_ap_uniform (eps / 2) H2q) as [M [d0 [Hd0 Hcore]]].
  destruct (q_arch_inv d0 Hd0) as [Nq HNq].
  exists (Nq + 2)%nat. exists M.
  intros m n Hm0 Hn.
  assert (Hm2 : (Nq + 2 <= m)%nat) by (apply (NatLe_drop (Nq + 2) m); exact Hm0).
  assert (Hq_d0 : Qle (1 / ((Z.of_nat (Datatypes.S m))%Z # 1)%Q) d0).
  { assert (Hcore2 : QleT' (1 * Qinv ((Z.of_nat (Datatypes.S m))%Z # 1)%Q)
                        (Qinv (Z.of_nat (Nq + 2) # 1))).
    { apply (b5n_xinv_le 1 ((Z.of_nat (Datatypes.S m))%Z # 1)%Q
                            ((Z.of_nat (Nq + 2)) # 1)).
      - unfold Qlt. simpl. lia.
      - unfold Qlt. simpl. lia.
      - rewrite (Qmult_1_l ((Z.of_nat (Nq + 2)) # 1)).
        unfold Qle. simpl. lia. }
    apply (Qle_trans _ (1 * Qinv ((Z.of_nat (Datatypes.S m))%Z # 1)%Q) _).
    - apply qeq_le_p. unfold Qdiv. ring.
    - apply (Qle_trans _ (Qinv (Z.of_nat (Nq + 2) # 1)) _).
      + apply QleT'_to_Qle. exact Hcore2.
      + apply (Qle_trans _ (1 / (Z.of_nat (Nq + 2) # 1)) _).
        * apply qeq_le_p. unfold Qdiv. ring.
        * apply (Qlt_le_weak _ _ (QltT_to_Qlt _ _ HNq)). }
  assert (HA3 : QleT' (Qabs (projT1 (real_plus x hx) n
                           - abl9b_ext_km (Datatypes.S m)
                             * projT1 (real_plus x hx) n)) d0)
    by (apply (abl9b_ext_kmdiff_bnd m (projT1 (real_plus x hx) n) d0);
        [exact (Hxh n) | exact Hq_d0]).
  assert (HB3 : QleT' (Qabs (projT1 x n
                           - abl9b_ext_km (Datatypes.S m) * projT1 x n)) d0)
    by (apply (abl9b_ext_kmdiff_bnd m (projT1 x n) d0);
        [exact (Hx n) | exact Hq_d0]).
  assert (Hm1 : NatLe 1 (Datatypes.S m)) by (apply NatLe_lift; lia).
  (* projection-shape congruences: the uniform-continuity core consumes
     the scaled coordinates in projection form *)
  assert (HA2m : QleT' (Qabs (projT1 (real_mult (real_const (abl9b_ext_km (Datatypes.S m)))
                                            (real_plus x hx)) n)) 1).
  { apply Qle_to_QleT'.
    assert (Hcf : Qabs (projT1 (real_mult (real_const (abl9b_ext_km (Datatypes.S m)))
                                       (real_plus x hx)) n)
                  == Qabs (abl9b_ext_km (Datatypes.S m) * projT1 (real_plus x hx) n)).
    { apply Qabs_wd. apply qeqT_imp_qeq. apply abl9b_ext_scx_proj. }
    rewrite Hcf.
    exact (QleT'_to_Qle _ _ (abl9b_ext_scaled_bnd (Datatypes.S m)
              (projT1 (real_plus x hx) n) Hm1 (Hxh n))). }
  assert (HB2m : QleT' (Qabs (projT1 (real_mult (real_const (abl9b_ext_km (Datatypes.S m))) x) n)) 1).
  { apply Qle_to_QleT'.
    assert (Hcf : Qabs (projT1 (real_mult (real_const (abl9b_ext_km (Datatypes.S m))) x) n)
                  == Qabs (abl9b_ext_km (Datatypes.S m) * projT1 x n)).
    { apply Qabs_wd. apply qeqT_imp_qeq. apply abl9b_ext_scx_proj. }
    rewrite Hcf.
    exact (QleT'_to_Qle _ _ (abl9b_ext_scaled_bnd (Datatypes.S m) (projT1 x n) Hm1 (Hx n))). }
  assert (HA3m : QleT' (Qabs (projT1 (real_plus x hx) n
                          - projT1 (real_mult (real_const (abl9b_ext_km (Datatypes.S m)))
                                             (real_plus x hx)) n)) d0).
  { apply Qle_to_QleT'.
    assert (Hcf : Qabs (projT1 (real_plus x hx) n
                     - projT1 (real_mult (real_const (abl9b_ext_km (Datatypes.S m)))
                                        (real_plus x hx)) n)
                  == Qabs (projT1 (real_plus x hx) n
                          - abl9b_ext_km (Datatypes.S m) * projT1 (real_plus x hx) n)).
    { apply Qabs_wd.
      rewrite (qeqT_imp_qeq _ _ (abl9b_ext_scx_proj
                 (abl9b_ext_km (Datatypes.S m)) (real_plus x hx) n)).
      reflexivity. }
    rewrite Hcf.
    exact (QleT'_to_Qle _ _ HA3). }
  assert (HB3fm : QleT' (Qabs (projT1 (real_mult (real_const (abl9b_ext_km (Datatypes.S m))) x) n
                           - projT1 x n)) d0).
  { apply Qle_to_QleT'.
    assert (Hcf : Qabs (projT1 (real_mult (real_const (abl9b_ext_km (Datatypes.S m))) x) n
                     - projT1 x n)
                  == Qabs (- (projT1 x n - abl9b_ext_km (Datatypes.S m) * projT1 x n))).
    { apply Qabs_wd.
      rewrite (qeqT_imp_qeq _ _ (abl9b_ext_scx_proj (abl9b_ext_km (Datatypes.S m)) x n)).
      ring. }
    rewrite Hcf, Qabs_opp.
    exact (QleT'_to_Qle _ _ HB3). }
  (* coordinate projections *)
  assert (HYp : projT1 (abl9b_ext_lhs_pt x hx Hx Hxh) n
                == arctan_partial n (projT1 (real_plus x hx) n)
                   - arctan_partial n (projT1 x n)).
  { unfold abl9b_ext_lhs_pt.
    rewrite (prj_plus (cauchy_real_arctan (real_plus x hx) Hxh)
              (real_opp (cauchy_real_arctan x Hx)) n).
    rewrite (prj_opp (cauchy_real_arctan x Hx) n).
    rewrite (prj_arctan (real_plus x hx) Hxh n).
    rewrite (prj_arctan x Hx n).
    reflexivity. }
  assert (HSp : projT1 (abl9b_ext_lhs_sm m x hx Hx Hxh) n
                == arctan_partial n (projT1 (real_mult (real_const (abl9b_ext_km (Datatypes.S m)))
                                                   (real_plus x hx)) n)
                   - arctan_partial n (projT1 (real_mult (real_const (abl9b_ext_km (Datatypes.S m)))
                                                     x) n)).
  { unfold abl9b_ext_lhs_sm.
    rewrite (prj_plus
              (cauchy_real_arctan
                 (real_mult (real_const (abl9b_ext_km (Datatypes.S m)))
                            (real_plus x hx))
                 (abl9b_ext_km_cwu m (real_plus x hx) Hxh))
              (real_opp
                 (cauchy_real_arctan
                    (real_mult (real_const (abl9b_ext_km (Datatypes.S m))) x)
                    (abl9b_ext_km_cwu m x Hx))) n).
    rewrite (prj_opp
              (cauchy_real_arctan
                 (real_mult (real_const (abl9b_ext_km (Datatypes.S m))) x)
                 (abl9b_ext_km_cwu m x Hx)) n).
    rewrite (prj_arctan
              (real_mult (real_const (abl9b_ext_km (Datatypes.S m)))
                         (real_plus x hx))
              (abl9b_ext_km_cwu m (real_plus x hx) Hxh) n).
    rewrite (prj_arctan
              (real_mult (real_const (abl9b_ext_km (Datatypes.S m))) x)
              (abl9b_ext_km_cwu m x Hx) n).
    reflexivity. }
  (* the whole-expression congruence at the Qabs level, then the eps/2
     split on the Qle face; the strict face carries no rewrites *)
  assert (Habsp : Qabs (projT1 (abl9b_ext_lhs_sm m x hx Hx Hxh) n
                     - projT1 (abl9b_ext_lhs_pt x hx Hx Hxh) n)
                  == Qabs ((arctan_partial n (projT1 (real_plus x hx) n)
                            - arctan_partial n (projT1 (real_mult (real_const (abl9b_ext_km (Datatypes.S m)))
                                                               (real_plus x hx)) n))
                           + (arctan_partial n (projT1 (real_mult (real_const (abl9b_ext_km (Datatypes.S m))) x) n)
                              - arctan_partial n (projT1 x n)))).
  { apply (Qeq_trans _ (Qabs (- ((arctan_partial n (projT1 (real_plus x hx) n)
                                  - arctan_partial n (projT1 (real_mult (real_const (abl9b_ext_km (Datatypes.S m)))
                                                                     (real_plus x hx)) n))
                                 + (arctan_partial n (projT1 (real_mult (real_const (abl9b_ext_km (Datatypes.S m))) x) n)
                                    - arctan_partial n (projT1 x n))))) _).
    - apply Qabs_wd.
      rewrite HYp. rewrite HSp.
      ring.
    - apply Qabs_opp. }
  assert (Hc1 : QltT (Qabs (arctan_partial n (projT1 (real_plus x hx) n)
                            - arctan_partial n (projT1 (real_mult (real_const (abl9b_ext_km (Datatypes.S m)))
                                                               (real_plus x hx)) n)))
                      (eps / 2))
    by (exact (Hcore n (projT1 (real_plus x hx) n)
               (projT1 (real_mult (real_const (abl9b_ext_km (Datatypes.S m))) (real_plus x hx)) n)
               Hn (Hxh n) HA2m HA3m)).
  assert (Hc2 : QltT (Qabs (arctan_partial n (projT1 (real_mult (real_const (abl9b_ext_km (Datatypes.S m))) x) n)
                            - arctan_partial n (projT1 x n)))
                      (eps / 2))
    by (exact (Hcore n (projT1 (real_mult (real_const (abl9b_ext_km (Datatypes.S m))) x) n)
               (projT1 x n) Hn HB2m (Hx n) HB3fm)).
  assert (Heps2 : Qle (eps / 2 + eps / 2) eps)
    by (apply qeq_le_p; unfold Qdiv; field).
  apply Qlt_to_QltT.
  apply (Qle_lt_trans (Qabs (projT1 (abl9b_ext_lhs_sm m x hx Hx Hxh) n
                            - projT1 (abl9b_ext_lhs_pt x hx Hx Hxh) n))
                      (Qabs (arctan_partial n (projT1 (real_plus x hx) n)
                             - arctan_partial n (projT1 (real_mult (real_const (abl9b_ext_km (Datatypes.S m)))
                                                                (real_plus x hx)) n))
                       + Qabs (arctan_partial n (projT1 (real_mult (real_const (abl9b_ext_km (Datatypes.S m))) x) n)
                               - arctan_partial n (projT1 x n)))).
  - rewrite Habsp. apply Qabs_triangle.
  - apply (Qlt_le_trans _ (eps / 2 + eps / 2) _).
    + apply Qplus_lt_compat;
        [exact (QltT_to_Qlt _ _ Hc1) | exact (QltT_to_Qlt _ _ Hc2)].
    + exact Heps2.
Qed.

(* ============================================================ *)
(* Block 5: supply construction for the Hconv argument slot      *)
(*   (the scaled pair (x_m, h_m) := k_m * (x, h), and the point  *)
(*   w_m := h_m * inv(D_m) with D_m := 1 + k_m^2 (x+h) x).       *)
(*   Pointwise facts: x^2 >= 0 and hx >= -|h||x| give            *)
(*   (x+h)x >= -1/4 under the tail bound |h| < 1/4, hence D and  *)
(*   D_m are pointwise >= 3/4 (Block 1 applies); further         *)
(*   |D_m - D| = (1 - k_m^2)*|(x+h)x| <= 2/(m+1); the leading    *)
(*   term (1 - k_m)*inv D_m <= (1/(m+1))*(4/3); combined with    *)
(*   |h| <= 1/4 this yields the explicit rate (11/9)*(1/(m+1)).  *)
(* ============================================================ *)

Lemma abl9b_ext_abs_ge_self : forall a : Q, QleT' a (Qabs a).
Proof.
  intros a. apply Qle_to_QleT'.
  destruct (abl9b_ext_abs_pm a) as [[Hs He] | [Hs He]].
  - rewrite (qeqT_imp_qeq _ _ He). apply Qle_refl.
  - rewrite (qeqT_imp_qeq _ _ He).
    assert (Hq : Qle a 0) by (apply QleT'_to_Qle; exact Hs). nra.
Qed.

Lemma abl9b_ext_abs_neg_le : forall a : Q, QleT' (- (Qabs a)) a.
Proof.
  intros a. apply Qle_to_QleT'.
  destruct (abl9b_ext_abs_pm a) as [[Hs He] | [Hs He]].
  - rewrite (qeqT_imp_qeq _ _ He).
    assert (Hq : Qle 0 a) by (apply QleT'_to_Qle; exact Hs). nra.
  - rewrite (qeqT_imp_qeq _ _ He).
    assert (Hq : Qle a 0) by (apply QleT'_to_Qle; exact Hs). nra.
Qed.

(* pointwise lower-bound core: |h| < 1/4, |x| <= 1, |x+h| <= 1 give
   -1/4 <= (x+h)x (chain: x^2 >= 0; hx >= -|h||x| >= -(1/4)*1; sum >= -1/4) *)
Lemma abl9b_ext_pm_low : forall xq hxq : Q,
  Qlt (Qabs hxq) (1#4) -> Qle (Qabs xq) 1 -> Qle (Qabs (xq + hxq)) 1 ->
  QleT' (- (1#4)) ((xq + hxq) * xq).
Proof.
  intros xq hxq Hh4 Hx Hxh. apply Qle_to_QleT'.
  assert (Hx2 : Qle 0 (xq * xq)).
  { destruct (abl9b_ext_abs_pm xq) as [[Hs He] | [Hs He]].
    - apply Qmult_le_0_compat; apply QleT'_to_Qle; exact Hs.
    - assert (Hs' : Qle xq 0) by (apply QleT'_to_Qle; exact Hs).
      assert (Hn : Qle 0 (- xq)) by nra.
      assert (Hr : Qle 0 ((- xq) * (- xq)))
        by (apply Qmult_le_0_compat; exact Hn).
      apply (Qle_trans 0 ((- xq) * (- xq)) (xq * xq)).
      + exact Hr.
      + apply qeq_le_p. ring. }
  pose proof (QleT'_to_Qle _ _ (abl9b_ext_abs_neg_le (hxq * xq))) as Hnb.
  assert (Hneg : Qle (- (Qabs hxq * Qabs xq)) (hxq * xq)).
  { rewrite Qabs_Qmult in Hnb. exact Hnb. }
  assert (Hb4 : Qle (Qabs hxq) (1#4))
    by (apply (Qlt_le_weak (Qabs hxq) (1#4)); exact Hh4).
  assert (Hfac : Qle (Qabs hxq * Qabs xq) ((1#4) * 1)).
  { apply (Qle_trans _ (Qabs xq * (1#4)) _).
    - rewrite (Qmult_comm (Qabs hxq) (Qabs xq)).
      apply (qmult_le_l_q (Qabs hxq) (1#4) (Qabs xq)).
      + apply Qabs_nonneg.
      + exact Hb4.
    - rewrite (Qmult_comm (Qabs xq) (1#4)).
      apply (qmult_le_l_q (Qabs xq) 1 (1#4)).
      + unfold Qle; simpl; lia.
      + exact Hx. }
  assert (Hchain : Qle (- (1#4)) (hxq * xq)).
  { apply (Qle_trans _ (- (Qabs hxq * Qabs xq)) _).
    - apply (Qle_trans _ (- ((1#4) * 1)) _).
      + apply qeq_le_p. ring.
      + apply (Qopp_le_compat (Qabs hxq * Qabs xq) ((1#4) * 1)). exact Hfac.
    - exact Hneg. }
  assert (Hrr : (xq + hxq) * xq == xq * xq + hxq * xq) by ring.
  rewrite Hrr.
  apply (Qle_trans _ (0 + (- (1#4))) _).
  - apply qeq_le_p. ring.
  - apply Qplus_le_compat; [exact Hx2 | exact Hchain].
Qed.

(* D lower-bound core: c in [0,1] gives 3/4 <= 1 + c*((x+h)x)
   (c := 1 yields D; c := k_m^2 yields D_m) *)
Lemma abl9b_ext_D_low : forall c xq hxq : Q,
  Qle 0 c -> Qle c 1 -> Qlt (Qabs hxq) (1#4) ->
  Qle (Qabs xq) 1 -> Qle (Qabs (xq + hxq)) 1 ->
  QleT' (3#4) (1 + c * ((xq + hxq) * xq)).
Proof.
  intros c xq hxq Hc0 Hc1 Hh4 Hx Hxh. apply Qle_to_QleT'.
  pose proof (abl9b_ext_pm_low xq hxq Hh4 Hx Hxh) as Hpm.
  assert (Hcp : Qle (- (1#4)) (c * ((xq + hxq) * xq))).
  { assert (Hm1 : Qle (c * (- (1#4))) (c * ((xq + hxq) * xq)))
      by (apply (qmult_le_l_q (- (1#4)) ((xq + hxq) * xq) c);
          [exact Hc0 | apply QleT'_to_Qle; exact Hpm]).
    assert (Hm2 : Qle ((1#4) * c) ((1#4) * 1))
      by (apply (qmult_le_l_q c 1 (1#4));
          [unfold Qle; simpl; lia | exact Hc1]).
    assert (Hm2' : Qle (- (1#4)) (- ((1#4) * c))).
    { apply (Qle_trans _ (- ((1#4) * 1)) _).
      - apply qeq_le_p. ring.
      - apply (Qopp_le_compat ((1#4) * c) ((1#4) * 1)). exact Hm2. }
    apply (Qle_trans _ (- ((1#4) * c)) _).
    - exact Hm2'.
    - apply (Qle_trans _ (c * (- (1#4))) _).
      + apply qeq_le_p. ring.
      + exact Hm1. }
  apply (Qle_trans _ (1 + (- (1#4))) _).
  - apply qeq_le_p. ring.
  - apply Qplus_le_compat; [unfold Qle; simpl; lia | exact Hcp].
Qed.

(* scaled coordinates: x_m := k_m * u as a pure term *)
Definition abl9b_ext_xsc (m : nat) (u : Real) : Real :=
  real_mult (real_const (abl9b_ext_km (Datatypes.S m))) u.

Lemma abl9b_ext_xsc_proj : forall (m : nat) (u : Real) (n : nat),
  QeqT (projT1 (abl9b_ext_xsc m u) n)
       (abl9b_ext_km (Datatypes.S m) * projT1 u n).
Proof.
  intros m u n. apply qeq_imp_qeqT.
  rewrite (prj_mult (real_const (abl9b_ext_km (Datatypes.S m))) u n).
  rewrite (prj_const (abl9b_ext_km (Datatypes.S m)) n).
  reflexivity.
Qed.

Lemma abl9b_ext_q14_pos : QltT 0 (1#4).
Proof. apply Qlt_to_QltT. unfold Qlt. simpl. lia. Qed.

(* D_m pointwise strict positivity: |h_n| < 1/4 gives (1/4) < D_m,n *)
Lemma abl9b_ext_sca_Hd_pt : forall (m : nat) (x hx : Real) (N4 : nat)
  (HN4 : forall n : nat, NatLe N4 n -> Qlt (Qabs (projT1 hx n)) (1#4))
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x hx) n)) 1)
  (n : nat), NatLe N4 n ->
  QltT (1#4) (projT1 (real_plus real_one
         (real_mult (real_plus (abl9b_ext_xsc m x) (abl9b_ext_xsc m hx))
                    (abl9b_ext_xsc m x))) n
       - projT1 real_zero n).
Proof.
  intros m x hx N4 HN4 Hx Hxh n Hn.
  assert (Ht0 : Qle 0 (1 / ((Z.of_nat (Datatypes.S m))%Z # 1)%Q))
    by (apply QleT'_to_Qle; apply abl9b_ext_km_pos; apply NatLe_lift; lia).
  assert (Ht1 : Qle (1 / ((Z.of_nat (Datatypes.S m))%Z # 1)%Q) 1)
    by (apply QleT'_to_Qle; apply abl9b_ext_km_le1; apply NatLe_lift; lia).
  assert (Hk0 : Qle 0 (abl9b_ext_km (Datatypes.S m)))
    by (unfold abl9b_ext_km; nra).
  assert (Hk1 : Qle (abl9b_ext_km (Datatypes.S m)) 1)
    by (unfold abl9b_ext_km; nra).
  assert (Hkk0 : Qle 0 (abl9b_ext_km (Datatypes.S m)
                         * abl9b_ext_km (Datatypes.S m))).
  { apply (Qmult_le_0_compat (abl9b_ext_km (Datatypes.S m))
             (abl9b_ext_km (Datatypes.S m))); exact Hk0. }
  assert (Hkk1 : Qle (abl9b_ext_km (Datatypes.S m)
                      * abl9b_ext_km (Datatypes.S m)) 1).
  { apply (Qle_trans _ (abl9b_ext_km (Datatypes.S m) * 1) _).
    - apply (qmult_le_l_q (abl9b_ext_km (Datatypes.S m)) 1
               (abl9b_ext_km (Datatypes.S m))); [exact Hk0 | exact Hk1].
    - apply (Qle_trans _ (abl9b_ext_km (Datatypes.S m)) _).
      + apply qeq_le_p. ring.
      + exact Hk1. }
  assert (Hhn4 : Qlt (Qabs (projT1 hx n)) (1#4)) by (exact (HN4 n Hn)).
  assert (Hxn1 : Qle (Qabs (projT1 x n)) 1)
    by (apply QleT'_to_Qle; exact (Hx n)).
  assert (Hxhp : projT1 (real_plus x hx) n == projT1 x n + projT1 hx n)
    by (apply qeqT_imp_qeq; apply real_plus_proj).
  assert (Hxhn1 : Qle (Qabs (projT1 x n + projT1 hx n)) 1).
  { assert (Ht : Qle (Qabs (projT1 (real_plus x hx) n)) 1)
      by (apply QleT'_to_Qle; exact (Hxh n)).
    rewrite Hxhp in Ht. exact Ht. }
  assert (HDp : projT1 (real_plus real_one
               (real_mult (real_plus (abl9b_ext_xsc m x) (abl9b_ext_xsc m hx))
                          (abl9b_ext_xsc m x))) n
              - projT1 real_zero n
              == 1 + abl9b_ext_km (Datatypes.S m) * abl9b_ext_km (Datatypes.S m)
                     * ((projT1 x n + projT1 hx n) * projT1 x n)).
  { rewrite (prj_plus real_one
              (real_mult (real_plus (abl9b_ext_xsc m x) (abl9b_ext_xsc m hx))
                         (abl9b_ext_xsc m x)) n).
    rewrite (prj_mult (real_plus (abl9b_ext_xsc m x) (abl9b_ext_xsc m hx))
                            (abl9b_ext_xsc m x) n).
    rewrite (prj_plus (abl9b_ext_xsc m x) (abl9b_ext_xsc m hx) n).
    rewrite (qeqT_imp_qeq _ _ (abl9b_ext_xsc_proj m x n)).
    rewrite (qeqT_imp_qeq _ _ (abl9b_ext_xsc_proj m hx n)).
    rewrite (prj_one n). cbn [projT1 real_zero]. ring. }
  apply (qltT_eq_compat_r
          (projT1 (real_plus real_one
             (real_mult (real_plus (abl9b_ext_xsc m x) (abl9b_ext_xsc m hx))
                        (abl9b_ext_xsc m x))) n
           - projT1 real_zero n)
          (1 + abl9b_ext_km (Datatypes.S m) * abl9b_ext_km (Datatypes.S m)
               * ((projT1 x n + projT1 hx n) * projT1 x n))
          (1#4)).
  - apply qeq_imp_qeqT. exact HDp.
  - apply Qlt_to_QltT.
    pose proof (abl9b_ext_D_low (abl9b_ext_km (Datatypes.S m)
                                 * abl9b_ext_km (Datatypes.S m))
                  (projT1 x n) (projT1 hx n) Hkk0 Hkk1 Hhn4 Hxn1 Hxhn1) as Hlow.
    apply (Qlt_le_trans (1#4) (3#4)
             (1 + abl9b_ext_km (Datatypes.S m) * abl9b_ext_km (Datatypes.S m)
                  * ((projT1 x n + projT1 hx n) * projT1 x n))).
    * unfold Qlt. simpl. lia.
    * apply QleT'_to_Qle. exact Hlow.
Qed.

(* D_m positivity certificate as a pure term: the witness (1/4, N4) is
   syntactically visible, so the if-branch of the real_inv_pos body
   reduces definitionally on N4 (construction basis of the uniform
   (M,Nv) closure certificate below). *)
Definition abl9b_ext_sca_Hd (m : nat) (x hx : Real) (N4 : nat)
  (HN4 : forall n : nat, NatLe N4 n -> Qlt (Qabs (projT1 hx n)) (1#4))
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x hx) n)) 1)
  : real_lt real_zero (real_plus real_one
      (real_mult (real_plus (abl9b_ext_xsc m x) (abl9b_ext_xsc m hx))
                 (abl9b_ext_xsc m x))) :=
  existT _ (1#4)
    (pair abl9b_ext_q14_pos
          (existT _ N4
             (fun (n : nat) (Hn : NatLe N4 n) =>
               abl9b_ext_sca_Hd_pt m x hx N4 HN4 Hx Hxh n Hn))).

(* scaled w and its pointwise projection (direct projection of the
   real_inv_pos body; the witness N4 is uniform) *)
Definition abl9b_ext_ws (m : nat) (x hx : Real) (N4 : nat)
  (HN4 : forall n : nat, NatLe N4 n -> Qlt (Qabs (projT1 hx n)) (1#4))
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x hx) n)) 1) : Real :=
  abl9b_w (abl9b_ext_xsc m x) (abl9b_ext_xsc m hx)
          (abl9b_ext_sca_Hd m x hx N4 HN4 Hx Hxh).

Lemma abl9b_ext_ws_proj : forall (m : nat) (x hx : Real) (N4 : nat)
  (HN4 : forall n : nat, NatLe N4 n -> Qlt (Qabs (projT1 hx n)) (1#4))
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x hx) n)) 1)
  (n : nat), NatLe N4 n ->
  QeqT (projT1 (abl9b_ext_ws m x hx N4 HN4 Hx Hxh) n)
       (abl9b_ext_km (Datatypes.S m) * projT1 hx n
        * Qinv (1 + (abl9b_ext_km (Datatypes.S m) * (projT1 x n + projT1 hx n))
                * (abl9b_ext_km (Datatypes.S m) * projT1 x n))).
Proof.
  intros m x hx N4 HN4 Hx Hxh n Hn.
  apply qeq_imp_qeqT.
  assert (Hnle : (N4 <= n)%nat) by (apply (NatLe_drop N4 n); exact Hn).
  unfold abl9b_ext_ws, abl9b_w, abl9b_ext_sca_Hd.
  (* destruct x and hx together: inside the real_inv_pos body the
     x-match precedes the certificate match, so the certificate match is
     unreachable while x is intact (same proof shape as real_inv_proj);
     the certificate is a pure term Definition, hence the witness N4 is
     definitionally visible, no injection needed. *)
  destruct x as [u Hu]. destruct hx as [v Hv].
  unfold real_inv_pos.
  cbn [projT1 real_plus real_one real_mult real_const abl9b_ext_xsc].
  rewrite (leb_true _ _ Hnle).
  cbn [projT1 real_plus real_one real_mult real_const abl9b_ext_xsc].
  (* the difference sits under Qinv, which has no setoid instance, so
     the argument change is transported through Qinv_comp *)
  assert (Hd1 : (1 + (abl9b_ext_km (Datatypes.S m) * u n
                     + abl9b_ext_km (Datatypes.S m) * v n)
                 * (abl9b_ext_km (Datatypes.S m) * u n))%Q
                == (1 + abl9b_ext_km (Datatypes.S m) * (u n + v n)
                    * (abl9b_ext_km (Datatypes.S m) * u n))%Q) by ring.
  assert (Hd2 : Qinv (1 + (abl9b_ext_km (Datatypes.S m) * u n
                          + abl9b_ext_km (Datatypes.S m) * v n)
                      * (abl9b_ext_km (Datatypes.S m) * u n))
                == Qinv (1 + abl9b_ext_km (Datatypes.S m) * (u n + v n)
                         * (abl9b_ext_km (Datatypes.S m) * u n)))
    by (apply Qinv_comp; exact Hd1).
  rewrite Hd2.
  reflexivity.
Qed.

(* rate core (pointwise atomic shape, t := 1/(m+1)): explicit
   coefficient 11/9 (leading term t*(4/3), second term (16/9)*2*t,
   times |h| <= 1/4; the final leaf closes linearly by nra) *)
Lemma abl9b_ext_ws_rate_core : forall (h xn t : Q),
  Qlt (Qabs h) (1#4) ->
  Qle (Qabs xn) 1 -> Qle (Qabs (xn + h)) 1 ->
  Qle 0 t -> Qle t 1 ->
  QleT' (Qabs ((1 - t) * h * Qinv (1 + ((1 - t) * (xn + h)) * ((1 - t) * xn))
             - h * Qinv (1 + (xn + h) * xn)))
      ((11#9) * t).
Proof.
  intros h xn t Hh4 Hx Hxh Ht0 Ht1. apply Qle_to_QleT'.
  assert (HabsHn : Qle (Qabs h) (1#4))
    by (apply (Qlt_le_weak (Qabs h) (1#4)); exact Hh4).
  assert (Hkksq0 : Qle 0 ((1 - t) * (1 - t))) by nra.
  assert (Hkksq1 : Qle ((1 - t) * (1 - t)) 1) by nra.
  assert (Hdm : Qle (3#4) (1 + ((1 - t) * (xn + h)) * ((1 - t) * xn))).
  { pose proof (abl9b_ext_D_low ((1 - t) * (1 - t)) xn h
                  Hkksq0 Hkksq1 Hh4 Hx Hxh) as Hdm0.
    apply (Qle_trans _ (1 + ((1 - t) * (1 - t)) * ((xn + h) * xn)) _).
    - apply QleT'_to_Qle. exact Hdm0.
    - apply qeq_le_p. ring. }
  assert (Hc01 : Qle 0 1) by (unfold Qle; simpl; lia).
  assert (Hc11 : Qle 1 1) by (unfold Qle; simpl; lia).
  assert (Hdn : Qle (3#4) (1 + (xn + h) * xn)).
  { pose proof (abl9b_ext_D_low 1 xn h Hc01 Hc11 Hh4 Hx Hxh) as Hdn0.
    apply (Qle_trans _ (1 + 1 * ((xn + h) * xn)) _).
    - apply QleT'_to_Qle. exact Hdn0.
    - apply qeq_le_p. ring. }
  assert (HdmP : Qlt 0 (1 + ((1 - t) * (xn + h)) * ((1 - t) * xn)))
    by (apply (Qlt_le_trans 0 (3#4) _); [unfold Qlt; simpl; lia | exact Hdm]).
  assert (HdnP : Qlt 0 (1 + (xn + h) * xn))
    by (apply (Qlt_le_trans 0 (3#4) _); [unfold Qlt; simpl; lia | exact Hdn]).
  assert (H34p : Qlt 0 (3#4)) by (unfold Qlt; simpl; lia).
  assert (Hinv_m : Qle (Qinv (1 + ((1 - t) * (xn + h)) * ((1 - t) * xn))) (4#3)).
  { destruct (Qle_lt_or_eq (3#4) (1 + ((1 - t) * (xn + h)) * ((1 - t) * xn)) Hdm)
      as [Hlt | Heq].
    - apply (Qlt_le_weak _ (Qinv (3#4))).
      apply (proj1 (Qinv_lt_contravar (3#4) (1 + ((1 - t) * (xn + h))
                                        * ((1 - t) * xn)) H34p HdmP)).
      exact Hlt.
    - apply (Qle_trans _ (Qinv (3#4)) _).
      + apply qeq_le_p. apply Qinv_comp. apply (Qeq_sym _ _). exact Heq.
      + apply qeq_le_p. reflexivity. }
  assert (Hinv_n : Qle (Qinv (1 + (xn + h) * xn)) (4#3)).
  { destruct (Qle_lt_or_eq (3#4) (1 + (xn + h) * xn) Hdn) as [Hlt | Heq].
    - apply (Qlt_le_weak _ (Qinv (3#4))).
      apply (proj1 (Qinv_lt_contravar (3#4) (1 + (xn + h) * xn) H34p HdnP)).
      exact Hlt.
    - apply (Qle_trans _ (Qinv (3#4)) _).
      + apply qeq_le_p. apply Qinv_comp. apply (Qeq_sym _ _). exact Heq.
      + apply qeq_le_p. reflexivity. }
  assert (HLip : Qle (Qabs (Qinv (1 + ((1 - t) * (xn + h)) * ((1 - t) * xn))
                              - Qinv (1 + (xn + h) * xn)))
                     ((16#9)
                      * Qabs ((1 + ((1 - t) * (xn + h)) * ((1 - t) * xn))
                              - (1 + (xn + h) * xn)))).
  { apply QleT'_to_Qle. apply abl9b_ext_qinv_lip.
    - apply Qle_to_QleT'. exact Hdm.
    - apply Qle_to_QleT'. exact Hdn. }
  assert (HabsP : Qle (Qabs ((xn + h) * xn)) 1).
  { rewrite Qabs_Qmult.
    apply (Qle_trans _ (Qabs (xn + h) * 1) _).
    - apply (qmult_le_l_q (Qabs xn) 1 (Qabs (xn + h))).
      + apply Qabs_nonneg.
      + exact Hx.
    - apply (Qle_trans _ (Qabs (xn + h)) _).
      + apply qeq_le_p. ring.
      + exact Hxh. }
  assert (Hdd : Qle (Qabs ((1 + ((1 - t) * (xn + h)) * ((1 - t) * xn))
                           - (1 + (xn + h) * xn))) (2 * t)).
  { assert (Hald : (1 + ((1 - t) * (xn + h)) * ((1 - t) * xn))
                   - (1 + (xn + h) * xn)
                   == - ((1 - (1 - t) * (1 - t)) * ((xn + h) * xn))) by ring.
    assert (Habs1 : Qabs ((1 + ((1 - t) * (xn + h)) * ((1 - t) * xn))
                          - (1 + (xn + h) * xn))
                    == Qabs ((1 - (1 - t) * (1 - t)) * ((xn + h) * xn))).
    { apply (Qeq_trans _ (Qabs (- ((1 - (1 - t) * (1 - t)) * ((xn + h) * xn)))) _).
      - apply Qabs_wd. exact Hald.
      - apply Qabs_opp. }
    rewrite Habs1, Qabs_Qmult.
    assert (Hflip : Qabs (1 - (1 - t) * (1 - t)) == (1 - (1 - t) * (1 - t)))
      by (apply qeqT_imp_qeq; apply abl9b_ext_abs_eq; apply Qle_to_QleT'; nra).
    rewrite Hflip.
    apply (Qle_trans _ ((1 - (1 - t) * (1 - t)) * 1) _).
    - apply (qmult_le_l_q (Qabs ((xn + h) * xn)) 1
               (1 - (1 - t) * (1 - t))).
      + nra.
      + exact HabsP.
    - apply (Qle_trans _ (1 - (1 - t) * (1 - t)) _).
      + apply qeq_le_p. ring.
      + nra. }
  assert (Halg : (1 - t) * h * Qinv (1 + ((1 - t) * (xn + h)) * ((1 - t) * xn))
                 - h * Qinv (1 + (xn + h) * xn)
                 == h * ((- t) * Qinv (1 + ((1 - t) * (xn + h)) * ((1 - t) * xn))
                         + (Qinv (1 + ((1 - t) * (xn + h)) * ((1 - t) * xn))
                            - Qinv (1 + (xn + h) * xn)))) by ring.
  assert (Habs0 : Qabs ((1 - t) * h * Qinv (1 + ((1 - t) * (xn + h)) * ((1 - t) * xn))
                     - h * Qinv (1 + (xn + h) * xn))
                  == Qabs (h * ((- t) * Qinv (1 + ((1 - t) * (xn + h)) * ((1 - t) * xn))
                                + (Qinv (1 + ((1 - t) * (xn + h)) * ((1 - t) * xn))
                                   - Qinv (1 + (xn + h) * xn))))).
  { apply Qabs_wd. exact Halg. }
  rewrite Habs0, Qabs_Qmult.
  assert (HinvA0 : Qle 0 (Qinv (1 + ((1 - t) * (xn + h)) * ((1 - t) * xn))))
    by (apply (Qlt_le_weak 0 _); apply (Qinv_lt_0_compat _); exact HdmP).
  assert (HbA : Qle (Qabs ((- t) * Qinv (1 + ((1 - t) * (xn + h)) * ((1 - t) * xn))))
                    (t * (4#3))).
  { rewrite Qabs_Qmult, Qabs_opp.
    rewrite (Qabs_pos t Ht0).
    rewrite (Qabs_pos (Qinv (1 + ((1 - t) * (xn + h)) * ((1 - t) * xn))) HinvA0).
    apply (qmult_le_l_q (Qinv (1 + ((1 - t) * (xn + h)) * ((1 - t) * xn)))
             (4#3) t); [exact Ht0 | exact Hinv_m]. }
  assert (H160 : Qle 0 (16#9)) by (unfold Qle; simpl; lia).
  assert (HbB : Qle (Qabs (Qinv (1 + ((1 - t) * (xn + h)) * ((1 - t) * xn))
                        - Qinv (1 + (xn + h) * xn)))
                    ((16#9) * (2 * t))).
  { apply (Qle_trans _ ((16#9) * Qabs ((1 + ((1 - t) * (xn + h)) * ((1 - t) * xn))
                                  - (1 + (xn + h) * xn))) _).
    - exact HLip.
    - exact (qmult_le_l_q (Qabs ((1 + ((1 - t) * (xn + h)) * ((1 - t) * xn))
                                 - (1 + (xn + h) * xn))) (2 * t) (16#9)
               H160 Hdd). }
  assert (HposS : Qle 0 (t * (4#3) + (16#9) * (2 * t))) by nra.
  assert (Hfin : Qle ((1#4) * (t * (4#3) + (16#9) * (2 * t))) ((11#9) * t)) by nra.
  apply (Qle_trans _ (Qabs h * (Qabs ((- t) * Qinv (1 + ((1 - t) * (xn + h)) * ((1 - t) * xn)))
                                  + Qabs (Qinv (1 + ((1 - t) * (xn + h)) * ((1 - t) * xn))
                                          - Qinv (1 + (xn + h) * xn)))) _).
  - apply (qmult_le_l_q (Qabs ((- t) * Qinv (1 + ((1 - t) * (xn + h)) * ((1 - t) * xn))
                                + (Qinv (1 + ((1 - t) * (xn + h)) * ((1 - t) * xn))
                                   - Qinv (1 + (xn + h) * xn))))
             (Qabs ((- t) * Qinv (1 + ((1 - t) * (xn + h)) * ((1 - t) * xn)))
              + Qabs (Qinv (1 + ((1 - t) * (xn + h)) * ((1 - t) * xn))
                      - Qinv (1 + (xn + h) * xn)))).
    + apply Qabs_nonneg.
    + apply Qabs_triangle.
  - apply (Qle_trans _ (Qabs h * (t * (4#3) + (16#9) * (2 * t))) _).
    + apply (qmult_le_l_q (Qabs ((- t) * Qinv (1 + ((1 - t) * (xn + h)) * ((1 - t) * xn)))
                            + Qabs (Qinv (1 + ((1 - t) * (xn + h)) * ((1 - t) * xn))
                                    - Qinv (1 + (xn + h) * xn)))
               (t * (4#3) + (16#9) * (2 * t)) (Qabs h)).
      * apply Qabs_nonneg.
      * apply Qplus_le_compat; [exact HbA | exact HbB].
    + apply (Qle_trans _ ((1#4) * (t * (4#3) + (16#9) * (2 * t))) _).
      * apply (Qmult_le_compat_r (Qabs h) (1#4)
                   (t * (4#3) + (16#9) * (2 * t)));
          [exact HabsHn | exact HposS].
      * exact Hfin.
Qed.

Lemma abl9b_ext_ws_rate : forall (x hx : Real) (N4 : nat)
  (HN4 : forall n : nat, NatLe N4 n -> Qlt (Qabs (projT1 hx n)) (1#4))
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x hx) n)) 1)
  (Hd : real_lt real_zero (real_plus real_one (real_mult (real_plus x hx) x))),
  sigT (fun Nv : nat => forall m n : nat, NatLe 1 m -> NatLe Nv n ->
    QleT' (Qabs (projT1 (abl9b_ext_ws m x hx N4 HN4 Hx Hxh) n
               - projT1 (abl9b_w x hx Hd) n))
        ((11#9) * (1 / ((Z.of_nat (Datatypes.S m))%Z # 1)%Q))).
Proof.
  intros x hx N4 HN4 Hx Hxh Hd.
  destruct (real_inv_proj (real_plus real_one (real_mult (real_plus x hx) x)) Hd)
    as [NDn HDn].
  exists (Nat.max N4 NDn). intros m n Hm1 Hnv.
  pose proof (NatLe_drop (Nat.max N4 NDn) n Hnv) as Hnvle.
  assert (Hn4 : NatLe N4 n) by (apply NatLe_lift; lia).
  assert (Hndn : NatLe NDn n) by (apply NatLe_lift; lia).
  assert (Ht0 : Qle 0 (1 / ((Z.of_nat (Datatypes.S m))%Z # 1)%Q))
    by (apply QleT'_to_Qle; apply abl9b_ext_km_pos; apply NatLe_lift; lia).
  assert (Ht1 : Qle (1 / ((Z.of_nat (Datatypes.S m))%Z # 1)%Q) 1)
    by (apply QleT'_to_Qle; apply abl9b_ext_km_le1; apply NatLe_lift; lia).
  assert (Hhn4 : Qlt (Qabs (projT1 hx n)) (1#4)) by (exact (HN4 n Hn4)).
  assert (Hxn1 : Qle (Qabs (projT1 x n)) 1) by (apply QleT'_to_Qle; exact (Hx n)).
  assert (Hxhp : projT1 (real_plus x hx) n == projT1 x n + projT1 hx n)
    by (apply qeqT_imp_qeq; apply real_plus_proj).
  assert (Hxhn1 : Qle (Qabs (projT1 x n + projT1 hx n)) 1).
  { assert (Ht : Qle (Qabs (projT1 (real_plus x hx) n)) 1)
      by (apply QleT'_to_Qle; exact (Hxh n)).
    rewrite Hxhp in Ht. exact Ht. }
  pose proof (abl9b_ext_ws_proj m x hx N4 HN4 Hx Hxh n Hn4) as Hwmp.
  assert (Hw0p : projT1 (abl9b_w x hx Hd) n
                 == projT1 hx n * Qinv (1 + (projT1 x n + projT1 hx n)
                                        * projT1 x n)).
  { unfold abl9b_w.
    rewrite (prj_mult hx
               (real_inv_pos (real_plus real_one (real_mult (real_plus x hx) x)) Hd)
               n).
    rewrite (qeqT_imp_qeq _ _ (HDn n Hndn)).
    assert (HDp : projT1 (real_plus real_one (real_mult (real_plus x hx) x)) n
                  == 1 + (projT1 x n + projT1 hx n) * projT1 x n).
    { rewrite (prj_plus real_one (real_mult (real_plus x hx) x) n).
      rewrite (prj_mult (real_plus x hx) x n).
      rewrite (prj_plus x hx n).
      rewrite (prj_one n). cbn [projT1 real_zero]. ring. }
    rewrite HDp. reflexivity. }
  assert (Habs : Qabs (projT1 (abl9b_ext_ws m x hx N4 HN4 Hx Hxh) n
                     - projT1 (abl9b_w x hx Hd) n)
                  == Qabs (abl9b_ext_km (Datatypes.S m) * projT1 hx n
                           * Qinv (1 + (abl9b_ext_km (Datatypes.S m) * (projT1 x n + projT1 hx n))
                                   * (abl9b_ext_km (Datatypes.S m) * projT1 x n))
                           - projT1 hx n * Qinv (1 + (projT1 x n + projT1 hx n) * projT1 x n))).
  { apply Qabs_wd.
    rewrite (qeqT_imp_qeq _ _ Hwmp). rewrite Hw0p. reflexivity. }
  apply Qle_to_QleT'.
  rewrite Habs.
  (* the rate core instance is stated with (1 - t) spellings; the scaled
     factor unfolds to exactly that form *)
  exact (QleT'_to_Qle _ _ (abl9b_ext_ws_rate_core (projT1 hx n) (projT1 x n)
           (1 / ((Z.of_nat (Datatypes.S m))%Z # 1)%Q)
           Hhn4 Hxn1 Hxhn1 Ht0 Ht1)).
Qed.

(* (M,Nv) double-witness closure certificate: for a target d pick
   m >= Nq+1 via q_arch_inv at d*(9/11), so (11/9)/(m+1) <= d *)
Lemma abl9b_ext_ws_conv : forall (x hx : Real) (N4 : nat)
  (HN4 : forall n : nat, NatLe N4 n -> Qlt (Qabs (projT1 hx n)) (1#4))
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hxh : forall n : nat, QleT' (Qabs (projT1 (real_plus x hx) n)) 1)
  (Hd : real_lt real_zero (real_plus real_one (real_mult (real_plus x hx) x))),
  forall d : Q, Qlt 0 d ->
  sigT (fun M : nat => sigT (fun Nv : nat =>
    forall m : nat, (M <= m)%nat -> forall n : nat, (Nv <= n)%nat ->
    QleT' (Qabs (projT1 (abl9b_ext_ws m x hx N4 HN4 Hx Hxh) n
               - projT1 (abl9b_w x hx Hd) n)) d)).
Proof.
  intros x hx N4 HN4 Hx Hxh Hd d Hd0.
  destruct (abl9b_ext_ws_rate x hx N4 HN4 Hx Hxh Hd) as [Nv Hrate].
  assert (Hdp : Qlt 0 (d * (9#11)))
    by (apply (Qmult_lt_0_compat d (9#11)); [exact Hd0 | unfold Qlt; simpl; lia]).
  destruct (q_arch_inv (d * (9#11)) (Qlt_to_QltT _ _ Hdp)) as [Nq HNq].
  exists (Nq + 1)%nat. exists Nv. intros m Hm n Hn.
  assert (Hnv : NatLe Nv n) by (apply NatLe_lift; lia).
  assert (Hm1 : NatLe 1 m) by (apply NatLe_lift; lia).
  pose proof (Hrate m n Hm1 Hnv) as Hr.
  assert (Hminv : Qle (1 / ((Z.of_nat (Datatypes.S m))%Z # 1)%Q)
                      (1 / (Z.of_nat (Nq + 2) # 1))).
  { assert (HaDm : Qlt 0 ((Z.of_nat (Datatypes.S m))%Z # 1)%Q)
      by (unfold Qlt; simpl; lia).
    assert (HaDN : Qlt 0 ((Z.of_nat (Nq + 2)) # 1)) by (unfold Qlt; simpl; lia).
    assert (Hcore : Qle (Qinv ((Z.of_nat (Datatypes.S m))%Z # 1)%Q)
                        (Qinv (Z.of_nat (Nq + 2) # 1))).
    { destruct (Nat.eq_dec (Nq + 2) (Datatypes.S m)) as [Heq | Hne].
      - rewrite Heq. apply Qle_refl.
      - apply Qlt_le_weak.
        apply (proj1 (Qinv_lt_contravar (Z.of_nat (Nq + 2) # 1)
                  ((Z.of_nat (Datatypes.S m))%Z # 1)%Q HaDN HaDm)).
        unfold Qlt. simpl. lia. }
    apply (Qle_trans _ (Qinv ((Z.of_nat (Datatypes.S m))%Z # 1)%Q) _).
    - apply qeq_le_p. unfold Qdiv. ring.
    - apply (Qle_trans _ (Qinv (Z.of_nat (Nq + 2) # 1)) _).
      + exact Hcore.
      + apply qeq_le_p. unfold Qdiv. ring. }
  assert (H110 : Qle 0 (11#9)) by (unfold Qle; simpl; lia).
  apply Qle_to_QleT'.
  apply (Qle_trans _ ((11#9) * (1 / ((Z.of_nat (Datatypes.S m))%Z # 1)%Q)) _).
  - apply QleT'_to_Qle. exact Hr.
  - apply (Qle_trans _ ((11#9) * (1 / (Z.of_nat (Nq + 2) # 1))) _).
    + exact (qmult_le_l_q (1 / ((Z.of_nat (Datatypes.S m))%Z # 1)%Q)
               (1 / (Z.of_nat (Nq + 2) # 1)) (11#9) H110 Hminv).
    + apply (Qle_trans _ ((11#9) * (d * (9#11))) _).
      * apply (qmult_le_l_q (1 / (Z.of_nat (Nq + 2) # 1)) (d * (9#11)) (11#9)).
        -- exact H110.
        -- apply (Qlt_le_weak _ _ (QltT_to_Qlt _ _ HNq)).
      * apply qeq_le_p. field.
Qed.

(* ============================================================ *)
(* Block 6: real_eq <-> (M1,Nv) tail-semantics translation trio: *)
(*   the real_eq/cv shapes and the pointwise (M1,Nv) tail shape  *)
(*   are mutually translatable, so the three-term eps skeleton   *)
(*   and the (M1,Nv) closure certificate plug together directly. *)
(* ============================================================ *)

(* real_eq to the (M1,Nv) pointwise tail shape (M1 := 0, no m
   dependency; Nv witnesses eps/2) *)
Lemma abl9b_ext_req_to_tail : forall (Y Z : Real),
  real_eq Y Z ->
  forall d : Q, Qlt 0 d ->
  sigT (fun M1 : nat => sigT (fun Nv : nat =>
    forall m : nat, (M1 <= m)%nat -> forall n : nat, (Nv <= n)%nat ->
    QleT' (Qabs (projT1 Y n - projT1 Z n)) d)).
Proof.
  intros Y Z Hreq d Hd0.
  assert (Hd2 : Qlt 0 (d / 2)).
  { unfold Qdiv. apply (Qmult_lt_0_compat d (Qinv 2)).
    - exact Hd0.
    - apply Qinv_lt_0_compat. unfold Qlt. simpl. lia. }
  destruct (Hreq (d / 2) (Qlt_to_QltT _ _ Hd2)) as [N HN].
  exists 0%nat. exists N. intros m Hm n Hn.
  assert (Hnle : NatLe N n) by (apply NatLe_lift; lia).
  pose proof (HN n Hnle) as Hlt.
  apply Qle_to_QleT'.
  apply (Qle_trans (Qabs (projT1 Y n - projT1 Z n)) (d / 2) d).
  - exact (Qlt_le_weak (Qabs (projT1 Y n - projT1 Z n)) (d / 2)
           (QltT_to_Qlt (Qabs (projT1 Y n - projT1 Z n)) (d / 2) Hlt)).
  - assert (Hhalf : (d / 2)%Q == d * Qinv 2) by (unfold Qdiv; ring).
    rewrite Hhalf.
    apply (Qle_trans _ (d * 1) _).
    + apply (qmult_le_l_q (Qinv 2) 1 d).
      * exact (Qlt_le_weak 0 d Hd0).
      * apply (Qlt_le_weak (Qinv 2) 1). unfold Qlt. simpl. lia.
    + apply qeq_le_p. ring.
Qed.

(* cv shape to the (M1,Nv) pointwise tail shape (m0/N passed straight) *)
Lemma abl9b_ext_cv_to_tail : forall (Y : Real) (Ym : nat -> Real),
  abl9b_ext_cv Y Ym ->
  forall d : Q, Qlt 0 d ->
  sigT (fun M1 : nat => sigT (fun Nv : nat =>
    forall m : nat, (M1 <= m)%nat -> forall n : nat, (Nv <= n)%nat ->
    QleT' (Qabs (projT1 (Ym m) n - projT1 Y n)) d)).
Proof.
  intros Y Ym Hcv d Hd0.
  assert (Hd2 : Qlt 0 (d / 2)).
  { unfold Qdiv. apply (Qmult_lt_0_compat d (Qinv 2)).
    - exact Hd0.
    - apply Qinv_lt_0_compat. unfold Qlt. simpl. lia. }
  destruct (Hcv (d / 2) (Qlt_to_QltT _ _ Hd2)) as [m0 [N HN]].
  exists m0. exists N. intros m Hm n Hn.
  assert (Hnm : NatLe m0 m) by (apply NatLe_lift; lia).
  assert (Hnle : NatLe N n) by (apply NatLe_lift; lia).
  pose proof (HN m n Hnm Hnle) as Hlt.
  apply Qle_to_QleT'.
  apply (Qle_trans (Qabs (projT1 (Ym m) n - projT1 Y n)) (d / 2) d).
  - exact (Qlt_le_weak (Qabs (projT1 (Ym m) n - projT1 Y n)) (d / 2)
           (QltT_to_Qlt (Qabs (projT1 (Ym m) n - projT1 Y n)) (d / 2) Hlt)).
  - assert (Hhalf : (d / 2)%Q == d * Qinv 2) by (unfold Qdiv; ring).
    rewrite Hhalf.
    apply (Qle_trans _ (d * 1) _).
    + apply (qmult_le_l_q (Qinv 2) 1 d).
      * exact (Qlt_le_weak 0 d Hd0).
      * apply (Qlt_le_weak (Qinv 2) 1). unfold Qlt. simpl. lia.
    + apply qeq_le_p. ring.
Qed.

(* the (M1,Nv) pointwise tail shape back to the cv shape (eps/2
   indexing plus the eps/2 < eps half-gap) *)
Lemma abl9b_ext_tail_to_cv : forall (Y : Real) (Ym : nat -> Real),
  (forall d : Q, Qlt 0 d ->
    sigT (fun M1 : nat => sigT (fun Nv : nat =>
      forall m : nat, (M1 <= m)%nat -> forall n : nat, (Nv <= n)%nat ->
      QleT' (Qabs (projT1 (Ym m) n - projT1 Y n)) d))) ->
  abl9b_ext_cv Y Ym.
Proof.
  intros Y Ym Htail eps Heps.
  assert (Hd2 : Qlt 0 (eps / 2)).
  { unfold Qdiv. apply (Qmult_lt_0_compat eps (Qinv 2)).
    - apply QltT_to_Qlt. exact Heps.
    - apply Qinv_lt_0_compat. unfold Qlt. simpl. lia. }
  destruct (Htail (eps / 2) Hd2) as [M1 [Nv HM]].
  exists M1. exists Nv. intros m n Hm Hn.
  pose proof (HM m (NatLe_drop M1 m Hm) n (NatLe_drop Nv n Hn)) as Hle.
  assert (Hhalf : QltT (eps / 2) eps).
  { apply (abl9_Qlt_transfer_l ((Qinv 2) * eps) (eps * Qinv 2) eps).
    - ring.
    - apply (Qlt_le_trans ((Qinv 2) * eps) (1 * eps) eps).
      + apply (Qmult_lt_compat_r (Qinv 2) 1 eps).
        * apply QltT_to_Qlt. exact Heps.
        * unfold Qlt. simpl. lia.
      + apply qeq_le_p. ring. }
  apply Qlt_to_QltT.
  exact (Qle_lt_trans (Qabs (projT1 (Ym m) n - projT1 Y n)) (eps / 2) eps
           (QleT'_to_Qle _ _ Hle) (QltT_to_Qlt _ _ Hhalf)).
Qed.

(* ============================================================ *)
(* Assumption audit: one Print Assumptions per statement.        *)
(* ============================================================ *)

Print Assumptions qeq_le_p.
Print Assumptions prj_plus.
Print Assumptions prj_mult.
Print Assumptions prj_opp.
Print Assumptions prj_const.
Print Assumptions prj_abs.
Print Assumptions prj_one.
Print Assumptions prj_arctan.
Print Assumptions qmult_le_l_q.
Print Assumptions leb_true.
Print Assumptions abl9b_ext_abs_eq.
Print Assumptions abl9b_ext_abs_pm.
Print Assumptions abl9b_ext_qinv_lip.
Print Assumptions abl9b_ext_dom34_pos.
Print Assumptions abl9b_ext_inv_lip_real.
Print Assumptions abl9b_ext_le_of_bool_false.
Print Assumptions abl9b_ext_ge_of_bool_false.
Print Assumptions abl9b_ext_clamp_lip.
Print Assumptions abl9b_ext_km_pos.
Print Assumptions abl9b_ext_km_le1.
Print Assumptions abl9b_ext_scaled_bnd.
Print Assumptions abl9b_ext_scale_rate.
Print Assumptions abl9b_ext_threeterm.
Print Assumptions abl9b_ext_dm_rate.
Print Assumptions abl9b_ext_scx_proj.
Print Assumptions abl9b_ext_km_cwu.
Print Assumptions abl9b_ext_kmdiff_bnd.
Print Assumptions abl9b_ext_lhs_conv.
Print Assumptions abl9b_ext_abs_ge_self.
Print Assumptions abl9b_ext_abs_neg_le.
Print Assumptions abl9b_ext_pm_low.
Print Assumptions abl9b_ext_D_low.
Print Assumptions abl9b_ext_xsc_proj.
Print Assumptions abl9b_ext_q14_pos.
Print Assumptions abl9b_ext_sca_Hd_pt.
Print Assumptions abl9b_ext_sca_Hd.
Print Assumptions abl9b_ext_ws_proj.
Print Assumptions abl9b_ext_ws_rate_core.
Print Assumptions abl9b_ext_ws_rate.
Print Assumptions abl9b_ext_ws_conv.
Print Assumptions abl9b_ext_req_to_tail.
Print Assumptions abl9b_ext_cv_to_tail.
Print Assumptions abl9b_ext_tail_to_cv.
