(* ========================================================================= *)
(* UpAblMetaEngine_mte_sub1                                                   *)
(* Purpose: mte_* divergence-lower-bounds toolkit carried as a leaf: nat       *)
(*   embedding mte_nat_to_R, nat power mte_rpow, le/lt congruence and         *)
(*   monotonicity compat lemmas, rational-constant correspondence, and        *)
(*   positivity of powers, seeding the 1/T and exp divergence witnesses.      *)
(* Source: ConstructiveWorld_Live/UpAblMetaEngine.v lines 2809-3111,          *)
(*   verbatim transfer with all repairs included; only file ownership and     *)
(*   the Require face differ from the monolith.                               *)
(* Mission. Carry the canonical anchors [mte_nat_to_R], [mte_rpow],           *)
(*   [mte_lt_plus_one], [mte_lt_le_trans], [mte_le_congr],                    *)
(*   [mte_le_plus_compat], [mte_le_mult_compat_r], [mte_nat_mult_pos],        *)
(*   [mte_nat_to_R_S_pos], [mte_const_ext], [mte_nat_const_eq],               *)
(*   [mte_rpow_pos] as gate-present entities on the real-setoid carrier.      *)
(* Dependencies. [S01_BaseRing], [S02_CauchyComplete], [S03_QExp],            *)
(*   [S07_RealSetoidExpLog]; Stdlib [QArith], [List], [Setoid], [Lia].        *)
(* Gate status: born-in-place compile green; extraction magic 0/0.            *)
(* Custodian: leafification leaf seat, December 2026 cycle (sub1).            *)
(* Constructivity. Every proof closes with [Qed]; Print Assumptions sweep     *)
(*   17/17 Closed under the global context; zero admits, zero axiom use.      *)
(* Build. [rocq c -native-compiler no -q -Q <live> "" UpAblMetaEngine_mte_sub1.v]. *)
(* ========================================================================= *)

(* ---- Divergence lower bounds: nat embedding, Bernoulli-type power bounds, exp power iteration, and the 1/T and exp divergence witnesses ---- *)


Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround
               Lists.List Bool.Bool Arith.Arith.
Import ListNotations.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Lia QArith.Qminmax.

Fixpoint mte_nat_to_R (n : nat) : Real :=
  match n with
  | O => real_zero
  | Datatypes.S m => real_plus real_one (mte_nat_to_R m)
  end.

Fixpoint mte_rpow (b : Real) (n : nat) : Real :=
  match n with
  | O => real_one
  | Datatypes.S m => real_mult b (mte_rpow b m)
  end.

Lemma mte_lt_plus_r : forall a b c : Real,
  real_lt a b -> real_lt (real_plus a c) (real_plus b c).
Proof.
  intros a b c Hlt.
  destruct Hlt as [eps [Heps [N HN]]].
  unfold real_lt.
  exists eps. split.
  - exact Heps.
  - exists N. intros n Hn.
    assert (Hpt : projT1 (real_plus b c) n - projT1 (real_plus a c) n
                  == projT1 b n - projT1 a n).
    { assert (Ha : projT1 (real_plus a c) n == projT1 a n + projT1 c n)
        by (apply qeqT_imp_qeq; apply real_plus_proj).
      assert (Hb : projT1 (real_plus b c) n == projT1 b n + projT1 c n)
        by (apply qeqT_imp_qeq; apply real_plus_proj).
      rewrite Hb, Ha. field.
    }
    assert (Hcmp : Qcompare eps (projT1 (real_plus b c) n - projT1 (real_plus a c) n)
                 = Qcompare eps (projT1 b n - projT1 a n)).
    { apply (Qcompare_comp eps eps (Qeq_refl eps)). exact Hpt. }
    unfold QltT, Qlt_bool. rewrite Hcmp. exact (HN n Hn).
Qed.

Lemma mte_lt_plus_one : forall z : Real,
  real_lt z (real_plus real_one z).
Proof.
  intro z.
  destruct real_lt_zero_one as [eps [Heps [N HN]]].
  unfold real_lt.
  exists eps. split.
  - exact Heps.
  - exists N. intros n Hn.
    assert (Hpt : projT1 (real_plus real_one z) n - projT1 z n
                  == projT1 real_one n - projT1 real_zero n).
    { assert (Hp : projT1 (real_plus real_one z) n == projT1 real_one n + projT1 z n)
        by (apply qeqT_imp_qeq; apply real_plus_proj).
      assert (H1v : projT1 real_one n == 1%Q) by reflexivity.
      assert (H0v : projT1 real_zero n == 0%Q) by reflexivity.
      rewrite Hp, H1v, H0v. field.
    }
    assert (Hcmp : Qcompare eps (projT1 (real_plus real_one z) n - projT1 z n)
                 = Qcompare eps (projT1 real_one n - projT1 real_zero n)).
    { apply (Qcompare_comp eps eps (Qeq_refl eps)). exact Hpt. }
    unfold QltT, Qlt_bool. rewrite Hcmp. exact (HN n Hn).
Qed.

Lemma mte_le_congr : forall a b c : Real,
  real_eq a b -> real_le a c -> real_le b c.
Proof.
  intros a b c Heq Hle.
  unfold real_le in Hle.
  destruct Hle as [Hlt | Heqc].
  - left. exact (real_eq_lt_lt b a c (real_eq_sym a b Heq) Hlt).
  - right. exact (real_eq_trans b a c (real_eq_sym a b Heq) Heqc).
Qed.

Lemma mte_le_congr_l : forall a b c : Real,
  real_eq a b -> real_le b c -> real_le a c.
Proof.
  intros a b c Heq Hle.
  unfold real_le in Hle.
  destruct Hle as [Hlt | Heqc].
  - left. exact (real_eq_lt_lt a b c Heq Hlt).
  - right. exact (real_eq_trans a b c Heq Heqc).
Qed.

Lemma mte_le_congr_r : forall a b c : Real,
  real_le a b -> real_eq b c -> real_le a c.
Proof.
  intros a b c Hle Heq.
  unfold real_le in Hle.
  destruct Hle as [Hlt | Heqb].
  - left. exact (real_lt_eq_lt a b c Hlt Heq).
  - right. exact (real_eq_trans a b c Heqb Heq).
Qed.

Lemma mte_lt_le_trans : forall a b c : Real,
  real_lt a b -> real_le b c -> real_lt a c.
Proof.
  intros a b c Hlt Hle.
  unfold real_le in Hle.
  destruct Hle as [Hlt2 | Heq2].
  - exact (real_lt_trans a b c Hlt Hlt2).
  - exact (real_lt_eq_lt a b c Hlt Heq2).
Qed.

Lemma mte_lt_plus_l : forall u v w : Real,
  real_lt u v -> real_lt (real_plus w u) (real_plus w v).
Proof.
  intros u v w Huv.
  apply (real_eq_lt_lt (real_plus w u) (real_plus u w) (real_plus w v)).
  - exact (real_plus_comm w u).
  - exact (real_lt_eq_lt (real_plus u w) (real_plus v w) (real_plus w v)
             (mte_lt_plus_r u v w Huv) (real_plus_comm v w)).
Qed.

Lemma mte_le_plus_compat : forall a b c d : Real,
  real_le a b -> real_le c d -> real_le (real_plus a c) (real_plus b d).
Proof.
  intros a b c d Hle1 Hle2.
  unfold real_le in Hle1, Hle2.
  destruct Hle1 as [Hlt1 | Heq1]; destruct Hle2 as [Hlt2 | Heq2].
  - left. exact (real_lt_plus_compat a b c d Hlt1 Hlt2).
  - left. exact (real_lt_eq_lt (real_plus a c) (real_plus b c) (real_plus b d)
                   (mte_lt_plus_r a b c Hlt1)
                   (RealSetoid.real_eq_plus_compat b c b d (real_eq_refl b) Heq2)).
  - left. exact (real_eq_lt_lt (real_plus a c) (real_plus b c) (real_plus b d)
                   (RealSetoid.real_eq_plus_compat a c b c Heq1 (real_eq_refl c))
                   (mte_lt_plus_l c d b Hlt2)).
  - right. exact (RealSetoid.real_eq_plus_compat a c b d Heq1 Heq2).
Qed.

Lemma mte_le_mult_compat_r : forall a b c : Real,
  real_le a b -> real_lt real_zero c -> real_le (real_mult a c) (real_mult b c).
Proof.
  intros a b c Hle Hc.
  unfold real_le in Hle.
  destruct Hle as [Hlt | Heq].
  - left. exact (real_mult_lt_compat a b c Hlt Hc).
  - right. exact (RealSetoid.real_eq_mult_compat a c b c Heq (real_eq_refl c)).
Qed.

Lemma mte_nat_mult_pos : forall (n : nat) (z : Real),
  real_lt real_zero z -> real_le real_zero (real_mult (mte_nat_to_R n) z).
Proof.
  intros n z Hz.
  induction n as [| n IH].
  - right.
    exact (real_eq_sym _ _
             (real_eq_trans (real_mult (mte_nat_to_R 0) z)
                            (real_mult z (mte_nat_to_R 0)) real_zero
                 (real_mult_comm (mte_nat_to_R 0) z) (real_mult_zero z))).
  - assert (E : real_eq (real_mult (mte_nat_to_R (Datatypes.S n)) z)
                        (real_plus (real_mult (mte_nat_to_R n) z) z)).
    { apply (real_eq_trans _ (real_mult z (real_plus real_one (mte_nat_to_R n)))).
      - exact (real_mult_comm (real_plus real_one (mte_nat_to_R n)) z).
      - apply (real_eq_trans _
                 (real_plus (real_mult z real_one) (real_mult z (mte_nat_to_R n)))).
        + exact (real_distrib z real_one (mte_nat_to_R n)).
        + apply (real_eq_trans _ (real_plus z (real_mult z (mte_nat_to_R n)))).
          * exact (RealSetoid.real_eq_plus_compat (real_mult z real_one)
                     (real_mult z (mte_nat_to_R n))
                     z (real_mult z (mte_nat_to_R n))
                     (real_mult_one z)
                     (real_eq_refl (real_mult z (mte_nat_to_R n)))).
          * exact (real_eq_trans (real_plus z (real_mult z (mte_nat_to_R n)))
                     (real_plus (real_mult z (mte_nat_to_R n)) z)
                     (real_plus (real_mult (mte_nat_to_R n) z) z)
                     (real_plus_comm z (real_mult z (mte_nat_to_R n)))
                     (RealSetoid.real_eq_plus_compat (real_mult z (mte_nat_to_R n)) z
                        (real_mult (mte_nat_to_R n) z) z
                        (real_mult_comm z (mte_nat_to_R n)) (real_eq_refl z))).
    }
    unfold real_le in IH.
    destruct IH as [HltI | HeqI].
    + left.
      apply (real_lt_eq_lt real_zero (real_plus z (real_mult (mte_nat_to_R n) z))
               (real_mult (mte_nat_to_R (Datatypes.S n)) z)).
      * exact (real_eq_lt_lt real_zero (real_plus real_zero real_zero)
                 (real_plus z (real_mult (mte_nat_to_R n) z))
                 (real_eq_sym (real_plus real_zero real_zero) real_zero
                    (real_plus_zero real_zero))
                 (real_lt_plus_compat real_zero z real_zero
                    (real_mult (mte_nat_to_R n) z) Hz HltI)).
      * exact (real_eq_trans (real_plus z (real_mult (mte_nat_to_R n) z))
                 (real_plus (real_mult (mte_nat_to_R n) z) z)
                 (real_mult (mte_nat_to_R (Datatypes.S n)) z)
                 (real_plus_comm z (real_mult (mte_nat_to_R n) z))
                 (real_eq_sym _ _ E)).
    + left.
      apply (real_lt_eq_lt real_zero z (real_mult (mte_nat_to_R (Datatypes.S n)) z) Hz).
      * apply (real_eq_trans z (real_plus z real_zero)).
        -- exact (real_eq_sym (real_plus z real_zero) z (real_plus_zero z)).
        -- apply (real_eq_trans _ (real_plus z (real_mult (mte_nat_to_R n) z))).
           ++ exact (RealSetoid.real_eq_plus_compat z real_zero z
                        (real_mult (mte_nat_to_R n) z)
                        (real_eq_refl z) HeqI).
           ++ apply (real_eq_trans _
                        (real_plus (real_mult (mte_nat_to_R n) z) z)).
              ** exact (real_plus_comm z (real_mult (mte_nat_to_R n) z)).
              ** exact (real_eq_sym _ _ E).
Qed.

Lemma mte_nat_to_R_S_pos : forall n : nat,
  real_lt real_zero (mte_nat_to_R (Datatypes.S n)).
Proof.
  intro n.
  destruct (mte_nat_mult_pos n real_one real_lt_zero_one) as [HltH | HeqH].
  - assert (Hn : real_lt real_zero (mte_nat_to_R n))
      by (exact (real_lt_eq_lt real_zero (real_mult (mte_nat_to_R n) real_one)
                   (mte_nat_to_R n) HltH (real_mult_one (mte_nat_to_R n)))).
    exact (real_plus_positive real_one (mte_nat_to_R n) real_lt_zero_one Hn).
  - apply (real_lt_eq_lt real_zero real_one).
    + exact real_lt_zero_one.
    + apply (real_eq_trans _ (real_plus real_one real_zero)).
      * exact (real_eq_sym (real_plus real_one real_zero) real_one (real_plus_zero real_one)).
      * exact (RealSetoid.real_eq_plus_compat real_one real_zero real_one
                 (mte_nat_to_R n)
                 (real_eq_refl real_one)
                 (real_eq_sym (mte_nat_to_R n) real_zero
                    (real_eq_trans (mte_nat_to_R n)
                       (real_mult (mte_nat_to_R n) real_one) real_zero
                       (real_eq_sym _ _ (real_mult_one (mte_nat_to_R n)))
                       (real_eq_sym _ _ HeqH)))).
Qed.

Lemma mte_const_ext : forall c d : Q, c == d -> real_eq (real_const c) (real_const d).
Proof.
  intros c d Hcd. apply real_eq_of_zero_diff. intro k. apply qeq_imp_qeqT.
  assert (H1 : projT1 (real_const c) k == c) by (unfold real_const; reflexivity).
  assert (H2 : projT1 (real_const d) k == d) by (unfold real_const; reflexivity).
  rewrite H1, H2.
  destruct c as [a ca]; destruct d as [b cb].
  unfold Qeq in Hcd. simpl in Hcd.
  unfold Qminus, Qeq. simpl.
  rewrite Hcd. ring.
Qed.

Lemma mte_const_plus : forall c d : Q,
  real_eq (real_plus (real_const c) (real_const d)) (real_const (c + d)%Q).
Proof.
  intros c d. apply real_eq_of_zero_diff. intro k. apply qeq_imp_qeqT.
  assert (H1 : projT1 (real_plus (real_const c) (real_const d)) k
               == projT1 (real_const c) k + projT1 (real_const d) k)
    by (apply qeqT_imp_qeq; apply real_plus_proj).
  rewrite H1.
  assert (H2 : projT1 (real_const c) k == c) by (unfold real_const; reflexivity).
  assert (H3 : projT1 (real_const d) k == d) by (unfold real_const; reflexivity).
  assert (H4 : projT1 (real_const (c + d)%Q) k == (c + d)%Q)
    by (unfold real_const; reflexivity).
  rewrite H2, H3, H4. field.
Qed.

Lemma mte_nat_const_eq : forall n : nat,
  real_eq (mte_nat_to_R n) (real_const (Z.of_nat n # 1)%Q).
Proof.
  intro n. induction n as [| n IH].
  - apply real_eq_of_zero_diff. intro k. apply qeq_imp_qeqT.
    assert (H1 : projT1 (mte_nat_to_R 0) k == 0%Q) by reflexivity.
    assert (H2 : projT1 (real_const (Z.of_nat 0 # 1)%Q) k == (Z.of_nat 0 # 1)%Q)
      by (unfold real_const; reflexivity).
    rewrite H1, H2.
    assert (Hz : Z.of_nat 0 = 0%Z) by reflexivity.
    rewrite Hz. field.
  - assert (Hzs : Z.of_nat (Datatypes.S n) = Z.succ (Z.of_nat n))
      by apply Znat.Nat2Z.inj_succ.
    assert (Hzq : (Z.of_nat (Datatypes.S n) # 1)%Q == (1 + (Z.of_nat n # 1))%Q).
    { unfold Qeq. rewrite Hzs. cbn [Qnum Qden Qplus].
      rewrite !Z.mul_1_r. symmetry. apply Z.add_1_l. }
    apply (real_eq_trans _ (real_plus real_one (real_const (Z.of_nat n # 1)%Q))).
    + exact (RealSetoid.real_eq_plus_compat real_one (mte_nat_to_R n) real_one
               (real_const (Z.of_nat n # 1)%Q)
               (real_eq_refl real_one) IH).
    + apply (real_eq_trans _ (real_const (1 + (Z.of_nat n # 1))%Q)).
      * apply (real_eq_trans _
                 (real_plus (real_const (1#1)%Q) (real_const (Z.of_nat n # 1)%Q))).
        -- apply (RealSetoid.real_eq_plus_compat real_one
                       (real_const (Z.of_nat n # 1)%Q)
                       (real_const (1#1)%Q) (real_const (Z.of_nat n # 1)%Q)).
           ++ apply real_eq_of_zero_diff. intro k. apply qeq_imp_qeqT.
              assert (Ha : projT1 (real_const (1#1)%Q) k == (1#1)%Q)
                by (unfold real_const; reflexivity).
              assert (Hb1 : projT1 real_one k == 1%Q) by reflexivity.
              rewrite Ha, Hb1. field.
           ++ exact (real_eq_refl (real_const (Z.of_nat n # 1)%Q)).
        -- exact (mte_const_plus (1#1)%Q (Z.of_nat n # 1)%Q).
      * apply (mte_const_ext (1 + (Z.of_nat n # 1))%Q
                 (Z.of_nat (Datatypes.S n) # 1)%Q).
        exact (Qeq_sym _ _ Hzq).
Qed.

Lemma mte_rpow_pos : forall (b : Real) (n : nat),
  real_lt real_zero b -> real_lt real_zero (mte_rpow b n).
Proof.
  intros b n Hb. induction n as [| n IH].
  - exact real_lt_zero_one.
  - exact (real_mult_pos_compat b (mte_rpow b n) Hb IH).
Qed.
