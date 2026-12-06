(* ========================================================================= *)
(* Module   : abl9leaf_abl901                                                *)
(* Mission. Four Q-arithmetic base bounds for the interior part of the      *)
(*   atan-difference A2 formula: rho-ball convexity                         *)
(*   |(1-lam)*x + lam*y| <= r under 0 <= lam <= 1 and |x|, |y| <= r; the    *)
(*   qs bridge QeqT (qs N) (Z.of_nat N # 1); the walk-node bound            *)
(*   |(u-v)*inv(1+u*v)| <= 1/3 under |u-v| <= 1/4 and |u|, |v| <= 1; and    *)
(*   the walk-increment bound |dw| <= 2*|s|/((1-rho)*(1-rho)) under         *)
(*   |u|, |u+s| <= rho < 1 and |v| <= 1.  All conclusions are Set-carried.  *)
(* Dependencies. S01-S11 base chain; Stdlib QArith, Lia, Qfield, ZArith,    *)
(*   Setoid, Morphisms.  The qs subdivision family and the denominator and  *)
(*   division identities used inside the proofs are restated in place, so   *)
(*   the leaf carries no dependency outside the base chain.                 *)
(* References. atan-difference A2 module, section A: rho-ball convexity,    *)
(*   walk-node and walk-increment estimates, qs subdivision chain.          *)
(* Constructivity. All conclusions live in Set; proofs are constructive,    *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.    *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""              *)
(*   abl9leaf_abl901.v                                                      *)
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
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround
               Lists.List Bool.Bool Arith.Arith.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Lia QArith.Qminmax Structures.GenericMinMax.
From Stdlib Require Import QArith.Qfield.
From Stdlib Require Import ZArith Extraction.

(* Subdivision-index family qs: the equal-distance step-index sequence, *)
(* restated here with the same body so the statement face below stays *)
(* faithful to the source while carrying no dependency outside the *)
(* S01-S11 base chain. *)
Fixpoint qs (i : nat) : Q :=
  match i with
  | O => 0
  | Datatypes.S j => qs j + (1 # 1)
  end.

(* Section 1: Q-layer base bounds for the interior part. *)

(* A1. Rho-ball convexity: |(1-lam)*x + lam*y| <= r under |x|, |y| <= r and *)
(* 0 <= lam <= 1; the core estimate behind the walk-node rho bound. *)
Lemma abl9b2_q_convex_rho : forall (lam x y r : Q),
  Qle 0 lam -> Qle lam 1 ->
  Qle (Qabs x) r -> Qle (Qabs y) r ->
  QleT' (Qabs ((1 - lam) * x + lam * y)) r.
Proof.
  intros lam x y r Hl0 Hl1 Hx Hy.
  apply Qle_to_QleT'.
  assert (H1m : Qle 0 (1 - lam)).
  { apply (proj1 (Qle_minus_iff lam 1)). exact Hl1. }
  apply (Qle_trans (Qabs ((1 - lam) * x + lam * y))
                   ((1 - lam) * Qabs x + lam * Qabs y) r).
  - apply (Qle_trans (Qabs ((1 - lam) * x + lam * y))
                     (Qabs ((1 - lam) * x) + Qabs (lam * y))
                     ((1 - lam) * Qabs x + lam * Qabs y)).
    + apply Qabs_triangle.
    + apply Qplus_le_compat.
      * rewrite Qabs_Qmult.
        rewrite (Qabs_pos (1 - lam) H1m).
        apply Qle_refl.
      * rewrite Qabs_Qmult.
        rewrite (Qabs_pos lam Hl0).
        apply Qle_refl.
  - apply (Qle_trans ((1 - lam) * Qabs x + lam * Qabs y)
                     ((1 - lam) * r + lam * r) r).
    + apply Qplus_le_compat.
      * apply QleT'_to_Qle. apply (b3_qmult_le_l (Qabs x) r (1 - lam)).
        -- exact H1m.
        -- exact Hx.
      * apply QleT'_to_Qle. apply (b3_qmult_le_l (Qabs y) r lam).
        -- exact Hl0.
        -- exact Hy.
    + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
Defined.

(* A2. qs against its Z shape: qs N equals (Z.of_nat N # 1); this carries *)
(* the telescope end term N * c over into qs form. *)
Lemma abl9b2_qs_Z : forall N : nat, QeqT (qs N) (Z.of_nat N # 1).
Proof.
  intro N.
  apply qeq_imp_qeqT.
  induction N as [| m IH].
  - reflexivity.
  - cbn [qs]. rewrite IH. unfold Qeq. cbn. lia.
Defined.

(* A3. Walk-node bound: |u - v| <= 1/4 and |u|, |v| <= 1 give *)
(* |(u - v) * inv(1 + u * v)| <= 1/3; self-contained restatement of the *)
(* internal one-third chain of the walk-path bound, exported in the *)
(* strengthened shape that the telescope w-side slot requires. *)
Lemma abl9b2_wnode_bnd : forall (u v : Q),
  Qle (Qabs u) 1 -> Qle (Qabs v) 1 ->
  Qle (Qabs (u - v)) (1 # 4) ->
  QleT' (Qabs ((u - v) * Qinv (1 + u * v))) (1 # 3).
Proof.
  intros u v Hu Hv Huv.
  apply Qle_to_QleT'.
  assert (HabsM : forall a0 b0 : Q, Qabs (a0 - b0) == Qabs (b0 - a0)).
  { intros a0 b0.
    assert (Hr : b0 - a0 == - (a0 - b0)) by ring.
    rewrite Hr. rewrite Qabs_opp. reflexivity. }
  assert (Hq2s : forall t0 b0 : Q,
    Qle (Qabs t0) b0 -> And (Qle (- b0) t0) (Qle t0 b0)).
  { intros t0 b0 Hab0.
    assert (Hb0 : Qle 0 b0)
      by (apply (Qle_trans 0 (Qabs t0) b0); [apply Qabs_nonneg | exact Hab0]).
    destruct (Qlt_le_dec 0 t0) as [Htp | Htn].
    - assert (Ht0 : Qle 0 t0) by (apply Qlt_le_weak; exact Htp).
      assert (Habs : Qabs t0 == t0) by exact (Qabs_pos t0 Ht0).
      split.
      + apply (Qle_trans (- b0) 0 t0).
        * apply (Qle_trans (- b0) (- 0) 0).
          -- apply (Qopp_le_compat 0 b0). exact Hb0.
          -- apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
        * exact Ht0.
      + apply (Qle_trans t0 (Qabs t0) b0).
        * apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. apply Qeq_sym. exact Habs.
        * exact Hab0.
    - assert (Ht0' : Qle t0 0) by exact Htn.
      assert (Hnt0 : Qle 0 (- t0)) by (apply (Qopp_le_compat t0 0); exact Ht0').
      assert (Habs : Qabs t0 == - t0).
      { apply (Qeq_trans (Qabs t0) (Qabs (- t0))).
        - apply Qeq_sym. apply Qabs_opp.
        - exact (Qabs_pos (- t0) Hnt0). }
      split.
      + apply (Qle_trans (- b0) (- (- t0)) t0).
        * apply (Qopp_le_compat (- t0) b0).
          apply (Qle_trans (- t0) (Qabs t0) b0).
          -- apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. apply Qeq_sym. exact Habs.
          -- exact Hab0.
        * apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
      + apply (Qle_trans t0 0 b0).
        * exact Ht0'.
        * exact Hb0. }
  assert (Hqpd : forall a0 t0 : Q,
    Qle (Qabs a0) 1 -> Qle (Qabs t0) (1 # 4) ->
    Qle (3 # 4) (1 + (a0 + t0) * a0)).
  { intros a0 t0 Ha0 Ht0.
    destruct (Hq2s t0 (1 # 4) Ht0) as [Htl Htu].
    destruct (Hq2s a0 1 Ha0) as [Hal Hau].
    destruct (Qlt_le_dec 0 a0) as [Hap | Han].
    - assert (Ha0p : Qle 0 a0) by (apply Qlt_le_weak; exact Hap).
      assert (H34 : Qle (3 # 4) (63 # 64)) by (unfold Qle; simpl; lia).
      assert (Hta : Qle ((-1#4) * a0) (t0 * a0)).
      { apply (Qmult_le_compat_r (- (1#4)) t0 a0).
        exact Htl. exact Ha0p. }
      apply (Qle_trans (3#4) (0 + (63#64)) (1 + (a0 + t0) * a0)).
      + apply (Qle_trans (3#4) (63#64) (0 + (63#64))).
        * exact H34.
        * apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
      + apply (Qle_trans (0 + (63#64))
                         ((a0 - (1#8)) * (a0 - (1#8)) + (63#64))
                         (1 + (a0 + t0) * a0)).
        * apply Qplus_le_compat.
          -- apply QleT'_to_Qle. apply Qsquare_nonneg.
          -- apply Qle_refl.
        * apply (Qle_trans ((a0 - (1#8)) * (a0 - (1#8)) + (63#64))
                           (1 + a0 * a0 + (-1#4) * a0) (1 + (a0 + t0) * a0)).
          -- apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
          -- apply (Qle_trans (1 + a0 * a0 + (-1#4) * a0)
                              (1 + a0 * a0 + t0 * a0) (1 + (a0 + t0) * a0)).
             ++ apply Qplus_le_compat. apply Qle_refl. exact Hta.
             ++ apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
    - assert (Ha0n : Qle a0 0) by exact Han.
      assert (H34 : Qle (3 # 4) (63 # 64)) by (unfold Qle; simpl; lia).
      assert (Hta : Qle ((1#4) * a0) (t0 * a0)).
      { assert (E1 : t0 * a0 == (- t0) * (- a0)) by ring.
        assert (E2 : (1#4) * a0 == (- (1#4)) * (- a0)) by ring.
        apply (Qle_trans ((1#4) * a0) ((- (1#4)) * (- a0)) (t0 * a0)).
        - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. exact E2.
        - apply (Qle_trans ((- (1#4)) * (- a0)) ((- t0) * (- a0)) (t0 * a0)).
          + apply (Qmult_le_compat_r (- (1#4)) (- t0) (- a0)).
            * exact (Qopp_le_compat t0 (1#4) Htu).
            * apply (Qle_trans 0 (- 0) (- a0)).
              -- apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
              -- apply (Qopp_le_compat a0 0). exact Ha0n.
          + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. apply Qeq_sym. exact E1. }
      apply (Qle_trans (3#4) (0 + (63#64)) (1 + (a0 + t0) * a0)).
      + apply (Qle_trans (3#4) (63#64) (0 + (63#64))).
        * exact H34.
        * apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
      + apply (Qle_trans (0 + (63#64))
                         ((a0 + (1#8)) * (a0 + (1#8)) + (63#64))
                         (1 + (a0 + t0) * a0)).
        * apply Qplus_le_compat.
          -- apply QleT'_to_Qle. apply Qsquare_nonneg.
          -- apply Qle_refl.
        * apply (Qle_trans ((a0 + (1#8)) * (a0 + (1#8)) + (63#64))
                           (1 + a0 * a0 + (1#4) * a0) (1 + (a0 + t0) * a0)).
          -- apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
          -- apply (Qle_trans (1 + a0 * a0 + (1#4) * a0)
                              (1 + a0 * a0 + t0 * a0) (1 + (a0 + t0) * a0)).
             ++ apply Qplus_le_compat. apply Qle_refl. exact Hta.
             ++ apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring. }
  assert (Ht : Qle (Qabs (v - u)) (1 # 4)).
  { apply (Qle_trans (Qabs (v - u)) (Qabs (u - v)) (1 # 4)).
    - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. apply HabsM.
    - exact Huv. }
  assert (HD : Qle (3 # 4) (1 + v * u)).
  { pose proof (Hqpd u (v - u) Hu Ht) as Hd.
    apply (Qle_trans (3 # 4) (1 + (u + (v - u)) * u) (1 + v * u)).
    - exact Hd.
    - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring. }
  assert (HDeq : (1 + v * u == 1 + u * v)%Q) by ring.
  assert (HDq : Qle (3 # 4) (1 + u * v)).
  { rewrite <- HDeq. exact HD. }
  assert (H34 : Qlt 0 (3 # 4)) by (unfold Qlt; simpl; lia).
  assert (HDpos : Qlt 0 (1 + u * v)).
  { apply (Qlt_le_trans 0 (3 # 4) (1 + u * v)).
    - exact H34.
    - exact HDq. }
  assert (Hinv : Qle (Qinv (1 + u * v)) (4 # 3)).
  { destruct (Qle_lt_or_eq (3 # 4) (1 + u * v) HDq) as [Hlt | Heq].
    - apply Qlt_le_weak.
      exact (proj1 (Qinv_lt_contravar (3 # 4) (1 + u * v) H34 HDpos) Hlt).
    - rewrite (Qeq_sym _ _ Heq). apply Qle_refl. }
  assert (Hshape : Qabs ((u - v) * Qinv (1 + u * v))
                   == Qabs (u - v) * Qinv (1 + u * v)).
  { rewrite Qabs_Qmult. rewrite Qabs_Qinv.
    rewrite (Qabs_pos (1 + u * v) (Qlt_le_weak 0 (1 + u * v) HDpos)).
    reflexivity. }
  rewrite Hshape.
  apply (Qle_trans (Qabs (u - v) * Qinv (1 + u * v)) ((1 # 4) * (4 # 3)) (1 # 3)).
  - apply (Qmult_le_compat_nonneg (Qabs (u - v)) (1 # 4)
             (Qinv (1 + u * v)) (4 # 3)).
    + split; [apply Qabs_nonneg | exact Huv].
    + split.
      * apply Qinv_le_0_compat. apply Qlt_le_weak. exact HDpos.
      * exact Hinv.
  - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
Defined.

(* A4. Walk-increment bound: |u|, |u+s| <= rho < 1 and |v| <= 1 give *)
(* |dw| <= 2*|s| / ((1-rho)*(1-rho)); the division identity combined with *)
(* the two 1-rho denominator lower bounds, cross-multiplied; slot for the *)
(* w-line step bound. *)
Lemma abl9b2_winc_bnd : forall (rho u s v : Q),
  Qle 0 rho -> Qlt rho 1 ->
  Qle (Qabs u) rho -> Qle (Qabs (u + s)) rho -> Qle (Qabs v) 1 ->
  QleT' (Qabs ((u + s - v) * Qinv (1 + (u + s) * v)
             - (u - v) * Qinv (1 + u * v)))
      (2 * Qabs s * Qinv ((1 - rho) * (1 - rho))).
Proof.
  intros rho u s v Hr0 Hr1 Hu Hus Hv.
  apply Qle_to_QleT'.
  assert (H1mr : Qlt 0 (1 - rho))
    by (apply (proj1 (Qlt_minus_iff rho 1)); exact Hr1).
  assert (Hmlow : forall r0 a0 b0 : Q,
    Qle (Qabs a0) r0 -> Qle (Qabs b0) 1 -> Qle (- r0) (a0 * b0)).
  { intros r0 a0 b0 Ha0 Hb0.
    assert (Hab : Qle (Qabs (a0 * b0)) r0).
    { apply (Qle_trans (Qabs (a0 * b0)) (r0 * 1) r0).
      - rewrite Qabs_Qmult.
        apply (Qmult_le_compat_nonneg (Qabs a0) r0 (Qabs b0) 1).
        + split; [apply Qabs_nonneg | exact Ha0].
        + split; [apply Qabs_nonneg | exact Hb0].
      - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring. }
    apply (Qle_trans (- r0) (- (Qabs (a0 * b0))) (a0 * b0)).
    - exact (Qopp_le_compat (Qabs (a0 * b0)) r0 Hab).
    - destruct (proj1 (Qabs_Qle_condition (a0 * b0) (Qabs (a0 * b0)))
                  (Qle_refl (Qabs (a0 * b0)))) as [Hl _].
      exact Hl. }
  assert (Hm1 : Qle (- rho) ((u + s) * v))
    by exact (Hmlow rho (u + s) v Hus Hv).
  assert (Hm2 : Qle (- rho) (u * v))
    by exact (Hmlow rho u v Hu Hv).
  assert (Hd1 : Qle (1 - rho) (1 + (u + s) * v))
    by (apply Qplus_le_compat; [apply Qle_refl | exact Hm1]).
  assert (Hd2 : Qle (1 - rho) (1 + u * v))
    by (apply Qplus_le_compat; [apply Qle_refl | exact Hm2]).
  assert (Hnz1 : ~ (1 + (u + s) * v == 0)).
  { intro Hz. apply (Qlt_not_le 0 (1 + (u + s) * v)).
    - apply (Qlt_le_trans 0 (1 - rho) (1 + (u + s) * v)); [exact H1mr | exact Hd1].
    - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. exact Hz. }
  assert (Hnz2 : ~ (1 + u * v == 0)).
  { intro Hz. apply (Qlt_not_le 0 (1 + u * v)).
    - apply (Qlt_le_trans 0 (1 - rho) (1 + u * v)); [exact H1mr | exact Hd2].
    - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. exact Hz. }
  assert (Hwid : forall u0 v0 h0 : Q,
    ~ (1 + (u0 + h0) * v0 == 0) -> ~ (1 + u0 * v0 == 0) ->
    (u0 + h0 - v0) / (1 + (u0 + h0) * v0) - (u0 - v0) / (1 + u0 * v0)
    == h0 * (1 + v0 * v0) / ((1 + (u0 + h0) * v0) * (1 + u0 * v0))).
  { intros u0 v0 h0 K1 K2.
    assert (Hne2 : ~ ((1 + (u0 + h0) * v0) * (1 + u0 * v0) == 0)).
    { intros Hp. destruct (Qmult_integral (1 + (u0 + h0) * v0) (1 + u0 * v0) Hp)
        as [Hz | Hz].
      - apply K1. exact Hz.
      - apply K2. exact Hz. }
    field. split; assumption. }
  (* division shape into Qinv product shape, by definitional unfolding of Qdiv *)
  pose proof (Hwid u v s Hnz1 Hnz2) as Hid.
  assert (Hidd : (u + s - v) * Qinv (1 + (u + s) * v)
                 - (u - v) * Qinv (1 + u * v)
                 == s * (1 + v * v) * Qinv ((1 + (u + s) * v) * (1 + u * v))).
  { unfold Qdiv in Hid.
    exact Hid. }
  assert (HD1pos : Qlt 0 ((1 + (u + s) * v) * (1 + u * v))).
  { apply (Qmult_lt_0_compat (1 + (u + s) * v) (1 + u * v)).
    - apply (Qlt_le_trans 0 (1 - rho) (1 + (u + s) * v)); [exact H1mr | exact Hd1].
    - apply (Qlt_le_trans 0 (1 - rho) (1 + u * v)); [exact H1mr | exact Hd2]. }
  assert (Habss : Qabs (s * (1 + v * v) * Qinv ((1 + (u + s) * v) * (1 + u * v)))
                  == Qabs s * (1 + v * v) * Qinv ((1 + (u + s) * v) * (1 + u * v))).
  { rewrite !Qabs_Qmult.
    rewrite (Qabs_pos (1 + v * v)).
    - rewrite (Qabs_pos (Qinv ((1 + (u + s) * v) * (1 + u * v)))).
      + reflexivity.
      + apply Qlt_le_weak. apply Qinv_lt_0_compat. exact HD1pos.
    - apply (Qle_trans 0 (1 + 0) (1 + v * v)).
      + unfold Qle. simpl. lia.
      + apply Qplus_le_compat; [apply Qle_refl | apply QleT'_to_Qle; apply Qsquare_nonneg]. }
  assert (HabsSq : forall a0 : Q, Qabs a0 * Qabs a0 == a0 * a0).
  { intro a0. destruct (Qlt_le_dec a0 0) as [Hn | Hp].
    - assert (Habs : Qabs a0 == - a0).
      { apply Qabs_neg. apply Qlt_le_weak. exact Hn. }
      rewrite Habs. ring.
    - assert (Habs : Qabs a0 == a0).
      { apply (Qabs_pos a0). exact Hp. }
      rewrite Habs. reflexivity. }
  assert (Hvv2 : Qle (1 + v * v) 2).
  { apply (Qle_trans (1 + v * v) (1 + Qabs v * Qabs v) 2).
    - apply Qplus_le_compat; [apply Qle_refl | ].
      apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. apply (Qeq_sym _ _ (HabsSq v)).
    - apply (Qle_trans (1 + Qabs v * Qabs v) (1 + 1 * 1) 2).
      + apply Qplus_le_compat; [apply Qle_refl | ].
        apply (Qle_trans (Qabs v * Qabs v) (1 * Qabs v) (1 * 1)).
        * apply (Qmult_le_compat_r (Qabs v) 1 (Qabs v)).
          -- exact Hv.
          -- apply Qabs_nonneg.
        * apply QleT'_to_Qle. apply (b3_qmult_le_l (Qabs v) 1 1).
          -- exact (QleT'_to_Qle _ _ Qle_0_1).
          -- exact Hv.
      + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring. }
  assert (Hpre : Qle (1 * ((1 - rho) * (1 - rho)))
                     ((1 + (u + s) * v) * (1 + u * v))).
  { apply (Qle_trans (1 * ((1 - rho) * (1 - rho)))
                     ((1 - rho) * (1 - rho))
                     ((1 + (u + s) * v) * (1 + u * v))).
    - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
    - apply (Qmult_le_compat_nonneg (1 - rho) (1 + (u + s) * v)
                                    (1 - rho) (1 + u * v)).
      + split.
        * apply Qlt_le_weak. exact H1mr.
        * exact Hd1.
      + split.
        * apply Qlt_le_weak. exact H1mr.
        * exact Hd2. }
  assert (Hinvb : Qle (Qinv ((1 + (u + s) * v) * (1 + u * v)))
                      (Qinv ((1 - rho) * (1 - rho)))).
  { apply (Qle_trans (Qinv ((1 + (u + s) * v) * (1 + u * v)))
                     (1 * Qinv ((1 + (u + s) * v) * (1 + u * v)))
                     (Qinv ((1 - rho) * (1 - rho)))).
    - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
    - apply QleT'_to_Qle. apply (b5n_xinv_le 1 ((1 + (u + s) * v) * (1 + u * v))
                 ((1 - rho) * (1 - rho))).
      + exact HD1pos.
      + apply (Qmult_lt_0_compat (1 - rho) (1 - rho)); exact H1mr.
      + exact Hpre. }
  rewrite Hidd.
  rewrite Habss.
  apply (Qle_trans (Qabs s * (1 + v * v) * Qinv ((1 + (u + s) * v) * (1 + u * v)))
                   (2 * Qabs s * Qinv ((1 - rho) * (1 - rho)))
                   (2 * Qabs s * Qinv ((1 - rho) * (1 - rho)))).
  - apply (Qmult_le_compat_nonneg (Qabs s * (1 + v * v)) (2 * Qabs s)
             (Qinv ((1 + (u + s) * v) * (1 + u * v)))
             (Qinv ((1 - rho) * (1 - rho)))).
    + split.
      * apply (Qmult_le_0_compat (Qabs s) (1 + v * v)).
        -- apply Qabs_nonneg.
        -- apply (Qle_trans 0 (1 + 0) (1 + v * v)).
           ++ unfold Qle. simpl. lia.
           ++ apply Qplus_le_compat; [apply Qle_refl | apply QleT'_to_Qle; apply Qsquare_nonneg].
      * apply (Qle_trans (Qabs s * (1 + v * v)) (Qabs s * 2) (2 * Qabs s)).
        -- apply QleT'_to_Qle. apply (b3_qmult_le_l (1 + v * v) 2 (Qabs s)).
           ++ apply Qabs_nonneg.
           ++ exact Hvv2.
        -- apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
    + split.
      * apply Qlt_le_weak. apply Qinv_lt_0_compat. exact HD1pos.
      * exact Hinvb.
  - apply Qle_refl.
Defined.

Print Assumptions abl9b2_q_convex_rho.
Print Assumptions abl9b2_qs_Z.
Print Assumptions abl9b2_wnode_bnd.
Print Assumptions abl9b2_winc_bnd.
