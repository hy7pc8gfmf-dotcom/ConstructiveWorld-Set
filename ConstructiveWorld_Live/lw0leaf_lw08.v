(* ========================================================================= *)
(* Module   : lw0leaf_lw08                                                   *)
(* Mission. Order, absolute value and finite rational sum bridges for the    *)
(*   Leibniz separation module: triangle and termwise bounds for finite      *)
(*   sums, constant and shift closed forms, polynomial evaluation as a       *)
(*   finite sum, binomial versus factorial majorants, absolute value laws    *)
(*   for rational powers, the gate-open false branch bound, and the Niven    *)
(*   polynomial coefficient bound leibsep_coef_niven_le.                     *)
(* Dependencies. lw0leaf_lw01 (leibsep_gate_open); Stdlib QArith, Qminmax,   *)
(*   Lia, ZArith, ArithRing; development members S01_BaseRing,               *)
(*   S02_CauchyComplete, S03_QExp, S10_KVQuantTrig, PiEnvelope,              *)
(*   UpReqIrrationalCriterion, UpReqAltSumPos, LW2TrigBridge,                *)
(*   LW0MLicBridge, LW0PiIrrational, UpReqBanachAdd.                         *)
(* References. Leibniz alternating series remainder estimate; binomial       *)
(*   coefficient factorial majorization; Niven polynomial coefficient        *)
(*   bounds.                                                                 *)
(* Constructivity. All sum and order bounds live in Set (QleT', sigT);       *)
(*   proofs are constructive, every declared statement is closed under the   *)
(*   global context, and [coqchk] reports [Axioms: none].                    *)
(* Build. coqc -native-compiler no -q -Q <vo pool> "" -Q <leaf dir> ""       *)
(*   lw0leaf_lw08.v                                                          *)
(* ========================================================================= *)
From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import QArith.Qminmax.
From Stdlib Require Import Lia ZArith.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S10_KVQuantTrig.
Require Import PiEnvelope.
Require Import UpReqIrrationalCriterion.
Require Import UpReqAltSumPos.
Require Import LW2TrigBridge.
Require Import LW0MLicBridge.
Require Import LW0PiIrrational.
Require Export lw0leaf_lw01.
Require Import UpReqBanachAdd.
From Stdlib Require Import ArithRing.

(* ---------- Section 1: basic order bridges ---------- *)

(* Qeq to Qle (the stdlib Qeq_le verdict form; the Qle target stays plain
   rewrite compatible). *)
Lemma leibsep_qeq_le : forall x y : Q, x == y -> x <= y.
Proof.
  intros x y H. rewrite H. apply Qle_refl.
Qed.

Lemma leibsep_alt_abs_one : forall j : nat, Qabs (lw0_alt j) == 1%Q.
Proof.
  induction j as [|j IH].
  - reflexivity.
  - cbn [lw0_alt]. rewrite Qabs_opp. exact IH.
Qed.

(* ---------- Section 2: finite sum triangle and termwise bounds ---------- *)

(* Triangle bound for lw0_qsum. *)
Lemma leibsep_qsum_abs_tri : forall (g : nat -> Q) (m : nat),
  QleT' (Qabs (lw0_qsum g m)) (lw0_qsum (fun j => Qabs (g j)) m).
Proof.
  intros g m. induction m as [|m IH].
  - cbn [lw0_qsum]. apply qleT'_refl.
  - apply (qleT'_trans
            (Qabs (lw0_qsum g m + g (Datatypes.S m)))
            (Qabs (lw0_qsum g m) + Qabs (g (Datatypes.S m)))
            (lw0_qsum (fun j => Qabs (g j)) (Datatypes.S m))).
    + apply Qle_to_QleT'. apply Qabs_triangle.
    + apply qleT'_plus_compat; [exact IH | apply qleT'_refl].
Qed.

(* Termwise domination of one sum by another. *)
Lemma leibsep_qsum_le : forall (g h : nat -> Q) (m : nat),
  (forall j : nat, QleT' (g j) (h j)) ->
  QleT' (lw0_qsum g m) (lw0_qsum h m).
Proof.
  intros g h m H. induction m as [|m IH].
  - cbn [lw0_qsum]. apply H.
  - cbn [lw0_qsum]. apply qleT'_plus_compat; [exact IH | apply H].
Qed.

(* Monotonicity of a nonnegative sum in its length (zero tail extension). *)
Lemma leibsep_qsum_mono_len : forall (g : nat -> Q) (m : nat),
  (forall j : nat, QleT' 0 (g j)) ->
  QleT' (lw0_qsum g m) (lw0_qsum g (Datatypes.S m)).
Proof.
  intros g m H. cbn [lw0_qsum].
  apply (qleT'_trans (lw0_qsum g m) (lw0_qsum g m + 0)
          (lw0_qsum g (Datatypes.S m))).
  - apply qeq_leT'. apply qeq_imp_qeqT. ring.
  - apply qleT'_plus_compat; [apply qleT'_refl | apply H].
Qed.

(* ---------- Section 3: closed forms for finite sums ---------- *)

(* Closed form of a constant sum. *)
Lemma leibsep_qsum_const : forall (u : Q) (m : nat),
  lw0_qsum (fun _ => u) m == lw0_q_of_nat (Datatypes.S m) * u.
Proof.
  intros u m. induction m as [|m IH].
  - cbn [lw0_qsum].
    assert (H1 : lw0_q_of_nat 1 == 1%Q) by reflexivity.
    rewrite H1. ring.
  - cbn [lw0_qsum].
    replace (Datatypes.S (Datatypes.S m))%nat
      with ((Datatypes.S m) + 1)%nat by lia.
    rewrite (lw0_pitS_qof_add (Datatypes.S m) 1).
    rewrite IH.
    assert (H1 : lw0_q_of_nat 1 == 1%Q) by reflexivity.
    rewrite H1.
    ring.
Qed.

(* First term split of a sum (the evaluation coefficient assembly). *)
Lemma leibsep_qsum_shift : forall (g h : nat -> Q) (a x : Q) (J : nat),
  g 0%nat == a ->
  (forall i : nat, g (Datatypes.S i) == x * h i) ->
  lw0_qsum g (Datatypes.S J) == a + x * lw0_qsum h J.
Proof.
  intros g h a x J H0 HS. induction J as [|J IH].
  - cbn [lw0_qsum]. rewrite H0, HS. cbn [lw0_qsum]. ring.
  - cbn [lw0_qsum]. rewrite IH, HS. cbn [lw0_qsum]. ring.
Qed.

(* Evaluation of a polynomial as a finite coefficient sum (witnessed J form,
   no table length chains). *)
Lemma leibsep_eval_qsum_coef : forall (p : qpoly) (x : Q),
  sigT (fun J : nat =>
    qpoly_eval p x == lw0_qsum (fun j => lw0_coef j p * q_pow x j) J).
Proof.
  intros p x. induction p as [|a p IH].
  - exists 1%nat.
    cbn [qpoly_eval lw0_qsum lw0_coef q_pow]. ring.
  - destruct IH as [J HJ]. exists (Datatypes.S J).
    cbn [qpoly_eval]. symmetry. rewrite HJ.
    apply (leibsep_qsum_shift
             (fun j => lw0_coef j (cons a p) * q_pow x j)
             (fun i => lw0_coef i p * q_pow x i) a x J).
    + cbn [lw0_coef q_pow]. ring.
    + intros i. cbn [lw0_coef q_pow]. ring.
Qed.

(* ---------- Section 4: binomial and factorial majorants ---------- *)

(* Binomial nonnegative, out-of-range zero, factorial majorization. *)
Lemma leibsep_binom_nonneg : forall n k : nat, QleT' 0 (bpa_binom n k).
Proof.
  induction n as [|n IH]; intros k.
  - destruct k as [|k'].
    + reflexivity.
    + cbn [bpa_binom]. apply qleT'_refl.
  - destruct k as [|k'].
    + reflexivity.
    + apply (qleT'_trans 0 (0 + 0)
              (bpa_binom n k' + bpa_binom n (Datatypes.S k'))).
      * apply qeq_leT'. apply qeq_imp_qeqT. ring.
      * apply qleT'_plus_compat; [apply IH | apply IH].
Qed.

Lemma leibsep_binom_out : forall n k : nat, (n < k)%nat -> bpa_binom n k == 0%Q.
Proof.
  induction n as [|n IH]; intros k Hk.
  - destruct k as [|k']; [lia | reflexivity].
  - destruct k as [|k']; [lia | ].
    cbn [bpa_binom].
    rewrite (IH k' ltac:(lia)).
    rewrite (IH (Datatypes.S k') ltac:(lia)).
    ring.
Qed.

(* The nat to Q successor shape at least one micro piece (Qcompare
   elimination: the literal arm by reflexivity, the Gt arm by a Z-level
   clash).
   lw0_q_of_nat_ge_one is the ready-made pool piece and is reused directly,
   not rebuilt. *)

(* q_fact at least one. *)
Lemma leibsep_qfact_ge_one : forall n : nat, QleT' 1 (q_fact n).
Proof.
  induction n as [|n IH].
  - cbn [q_fact]. apply qleT'_refl.
  - apply (qleT'_trans 1 ((Z.of_nat (Datatypes.S n) # 1) * q_fact n)
            (q_fact (Datatypes.S n))).
    + apply Qle_to_QleT'.
      apply (Qmult_le_compat_nonneg 1
               (Z.of_nat (Datatypes.S n) # 1) 1 (q_fact n)).
      * split.
        -- exact (QleT'_to_Qle _ _ (lw0_q_of_nat_nonneg 1)).
        -- exact (QleT'_to_Qle _ _ (lw0_q_of_nat_ge_one n)).
      * split.
        -- exact (QleT'_to_Qle _ _ (lw0_q_of_nat_nonneg 1)).
        -- exact (QleT'_to_Qle _ _ IH).
    + apply qeq_leT'. apply qeq_imp_qeqT. rewrite (qeqT_imp_qeq _ _ (q_fact_succ n)). ring.
Qed.

Lemma leibsep_binom_le_qfact : forall n k : nat, QleT' (bpa_binom n k) (q_fact n).
Proof.
  induction n as [|n IH]; intros k.
  - destruct k as [|k'].
    + cbn [bpa_binom q_fact]. apply qleT'_refl.
    + cbn [bpa_binom q_fact]. reflexivity.
  - destruct k as [|k'].
    + apply (qleT'_trans 1 ((Z.of_nat (Datatypes.S n) # 1) * q_fact n)
              (q_fact (Datatypes.S n))).
      * apply Qle_to_QleT'.
        apply (Qmult_le_compat_nonneg 1
                 (Z.of_nat (Datatypes.S n) # 1) 1 (q_fact n)).
        -- split.
           ++ exact (QleT'_to_Qle _ _ (lw0_q_of_nat_nonneg 1)).
           ++ exact (QleT'_to_Qle _ _ (lw0_q_of_nat_ge_one n)).
        -- split.
           ++ exact (QleT'_to_Qle _ _ (lw0_q_of_nat_nonneg 1)).
           ++ exact (QleT'_to_Qle _ _ (leibsep_qfact_ge_one n)).
      * apply qeq_leT'. apply qeq_imp_qeqT. rewrite (qeqT_imp_qeq _ _ (q_fact_succ n)). ring.
    + cbn [bpa_binom].
      destruct n as [|m].
      * (* n = 0: binom 0 k' + binom 0 1 at most 1 *)
        destruct k' as [|k''].
        -- cbn [bpa_binom]. cbn [q_fact]. reflexivity.
        -- cbn [bpa_binom]. cbn [q_fact]. reflexivity.
      * (* n = S m at least 1: the q + q at most (S n)#1 times q
           coefficient chain *)
        apply (qleT'_trans
                (bpa_binom (Datatypes.S m) k'
                 + bpa_binom (Datatypes.S m) (Datatypes.S k'))
                (q_fact (Datatypes.S m) + q_fact (Datatypes.S m))
                (q_fact (Datatypes.S (Datatypes.S m)))).
        -- apply qleT'_plus_compat;
           [apply (IH k') | apply (IH (Datatypes.S k'))].
        -- apply (qleT'_trans
                  (q_fact (Datatypes.S m) + q_fact (Datatypes.S m))
                  ((Z.of_nat 2 # 1) * q_fact (Datatypes.S m))
                  (q_fact (Datatypes.S (Datatypes.S m)))).
           ++ apply qeq_leT'. apply qeq_imp_qeqT. ring.
           ++ apply (qleT'_trans
                     ((Z.of_nat 2 # 1) * q_fact (Datatypes.S m))
                     (q_fact (Datatypes.S m) * (Z.of_nat 2 # 1))
                     ((Z.of_nat (Datatypes.S (Datatypes.S m)) # 1)
                       * q_fact (Datatypes.S m))).
              ** apply qeq_leT'. apply qeq_imp_qeqT. ring.
              ** apply (qleT'_trans
                        (q_fact (Datatypes.S m) * (Z.of_nat 2 # 1))
                        (q_fact (Datatypes.S m)
                          * (Z.of_nat (Datatypes.S (Datatypes.S m)) # 1))
                        ((Z.of_nat (Datatypes.S (Datatypes.S m)) # 1)
                          * q_fact (Datatypes.S m))).
                 --- apply Qle_to_QleT'.
                     apply (lw0_q_mult_le_l (q_fact (Datatypes.S m))).
                     ++++ apply Qlt_le_weak. apply QltT_to_Qlt.
                          exact (q_fact_pos _).
                     ++++ exact (QleT'_to_Qle _ _
                              (lw0_q_of_nat_le_mono 2
                                 (Datatypes.S (Datatypes.S m)) ltac:(lia))).
                 --- apply qeq_leT'. apply qeq_imp_qeqT. ring.
Qed.

(* ---------- Section 5: absolute value laws for powers ---------- *)

(* The plus-minus one power has absolute value constantly one. *)
Lemma leibsep_qabs_pow_neg1 : forall i : nat, Qabs (q_pow (-1)%Q i) == 1%Q.
Proof.
  induction i as [|i IH].
  - reflexivity.
  - cbn [q_pow]. rewrite Qabs_Qmult.
    rewrite IH. reflexivity.
Qed.

(* |x^k| equals |x|^k. *)
Lemma leibsep_qabs_pow : forall (x : Q) (k : nat),
  Qabs (q_pow x k) == q_pow (Qabs x) k.
Proof.
  intros x k. induction k as [|k IH].
  - reflexivity.
  - cbn [q_pow]. rewrite Qabs_Qmult, IH. reflexivity.
Qed.

(* ---------- Section 6: sum extension and monotonicity ---------- *)

(* Zero tail extension of a sum (difference induction form). *)
Lemma leibsep_qsum_ext0 : forall (g : nat -> Q) (m d : nat),
  (forall j : nat, (m < j)%nat -> (j <= m + d)%nat -> g j == 0%Q) ->
  lw0_qsum g (m + d) == lw0_qsum g m.
Proof.
  intros g m d. induction d as [|d IH].
  - intros H. rewrite Nat.add_0_r. reflexivity.
  - intros H.
    replace (m + Datatypes.S d)%nat with (Datatypes.S (m + d))%nat by lia.
    cbn [lw0_qsum].
    rewrite (IH (fun j Hj1 Hj2 =>
              H j Hj1 (Nat.le_trans j (m + d) (m + Datatypes.S d)
                         Hj2 ltac:(lia)))).
    rewrite (H (Datatypes.S (m + d)) ltac:(lia) ltac:(lia)).
    ring.
Qed.

(* Multi-step monotonicity of a nonnegative sum. *)
Lemma leibsep_qsum_mono_len_multi : forall (g : nat -> Q) (m m' : nat),
  (forall j : nat, QleT' 0 (g j)) ->
  (m <= m')%nat ->
  QleT' (lw0_qsum g m) (lw0_qsum g m').
Proof.
  intros g m m' Hg Hmm.
  induction m' as [|m'' IH].
  - assert (Heq : m = 0%nat) by lia. subst m.
    apply qleT'_refl.
  - destruct (Nat.eq_dec m (Datatypes.S m'')) as [Heq | Hne].
    + subst m. apply qleT'_refl.
    + assert (Hlt : (m <= m'')%nat) by lia.
      specialize (IH Hlt).
      apply (qleT'_trans (lw0_qsum g m) (lw0_qsum g m'')
              (lw0_qsum g (Datatypes.S m''))).
      * exact IH.
      * cbn [lw0_qsum].
        apply (qleT'_trans (lw0_qsum g m'') (lw0_qsum g m'' + 0)
                (lw0_qsum g m'' + g (Datatypes.S m''))).
        -- apply qeq_leT'. apply qeq_imp_qeqT. ring.
        -- apply qleT'_plus_compat; [apply qleT'_refl | apply Hg].
Qed.

(* Exponent monotonicity of a common base power (base at least one). *)
Lemma leibsep_q_pow_exp_mono : forall (B : Q) (k m : nat),
  QleT' 1 B -> (k <= m)%nat -> QleT' (q_pow B k) (q_pow B m).
Proof.
  intros B k m HB Hkm.
  induction m as [|m IH].
  - assert (Heq : k = 0%nat) by lia. subst k.
    apply qleT'_refl.
  - destruct (Nat.eq_dec k (Datatypes.S m)) as [Heq | Hne].
    + subst k. apply qleT'_refl.
    + assert (Hlt : (k <= m)%nat) by lia.
      specialize (IH Hlt).
      cbn [q_pow].
      apply (qleT'_trans (q_pow B k) (1 * q_pow B m)
              (B * q_pow B m)).
      * apply (qleT'_trans (q_pow B k) (q_pow B m) (1 * q_pow B m)).
        -- exact IH.
        -- apply qeq_leT'. apply qeq_imp_qeqT. ring.
      * apply Qle_to_QleT'.
        apply (Qmult_le_compat_nonneg 1 B (q_pow B m) (q_pow B m)).
        -- split.
           ++ apply Qlt_le_weak. apply QltT_to_Qlt.
              exact (lw0_q_of_nat_lt0T_S 0%nat).
           ++ exact (QleT'_to_Qle _ _ HB).
        -- split.
           ++ apply QleT'_to_Qle. apply q_pow_nonneg.
              apply Qle_to_QleT'. apply (Qle_trans 0 1 B).
              ** exact (QleT'_to_Qle _ _ (lw0_q_of_nat_nonneg 1)).
              ** exact (QleT'_to_Qle _ _ HB).
           ++ apply Qle_refl.
Qed.

(* Positivity of a q power times a nonnegative factor. *)
Lemma leibsep_qpow_mul_nonneg : forall (x : Q) (k : nat) (y : Q),
  QleT' 0 x -> QleT' 0 y -> QleT' 0 (q_pow x k * y).
Proof.
  intros x k y Hx Hy.
  apply Qle_to_QleT'.
  apply Qmult_le_0_compat.
  * apply QleT'_to_Qle. apply q_pow_nonneg. exact Hx.
  * exact (QleT'_to_Qle _ _ Hy).
Qed.

(* ---------- Section 7: gate false branch bound ---------- *)

(* The false branch of the open gate carries the dual bound (the Qlt_le_dec
   clash form). *)
Lemma leibsep_gate_open_false : forall (q : Q) (N : nat) (c0 : Q),
  leibsep_gate_open q N c0 = false ->
  QleT' (Qabs ((lw0m_xL N - q)%Q)) (lw0m_e N + 2 * c0)%Q.
Proof.
  intros q N c0 H. unfold leibsep_gate_open in H.
  destruct (lw0m_e N + 2 * c0 ?= Qabs ((lw0m_xL N - q)%Q))%Q eqn:Hcmp.
  - (* Eq: e + 2c0 equals the distance, so the distance is at most e + 2c0 *)
    apply Qle_to_QleT'.
    rewrite <- (proj2 (Qeq_alt (lw0m_e N + 2 * c0)%Q
                         (Qabs ((lw0m_xL N - q)%Q))) Hcmp).
    apply Qle_refl.
  - (* Lt: the gate would be open, contradicting the false equation *)
    discriminate H.
  - (* Gt: the strict bound weakens to the non-strict one *)
    apply Qle_to_QleT'.
    apply Qlt_le_weak.
    exact (proj2 (Qgt_alt (lw0m_e N + 2 * c0)%Q
                    (Qabs ((lw0m_xL N - q)%Q))) Hcmp).
Qed.

(* ---------- Section 8: division cancellation and product laws ---------- *)

(* Division times divisor cancels (two instances of the K2 HE0 template). *)
Lemma leibsep_div_mul_cancel : forall (x : Q) (k : nat),
  (~ q_fact k == 0%Q) ->
  (q_pow x k / q_fact k * q_fact k)%Q == q_pow x k.
Proof.
  intros x k Hnz.
  unfold Qdiv.
  rewrite (Qmult_comm (q_pow x k * / q_fact k) (q_fact k)).
  rewrite Qmult_assoc.
  rewrite (Qmult_comm (q_fact k) (q_pow x k)).
  rewrite <- Qmult_assoc.
  rewrite (Qmult_inv_r (q_fact k) Hnz).
  ring.
Qed.

Lemma leibsep_div_mul : forall x y : Q,
  (~ y == 0%Q) -> (x / y * y)%Q == x.
Proof.
  intros x y H.
  unfold Qdiv.
  rewrite (Qmult_comm (x * / y) y).
  rewrite Qmult_assoc.
  rewrite (Qmult_comm y x).
  rewrite <- Qmult_assoc.
  rewrite (Qmult_inv_r y H).
  ring.
Qed.

(* Absolute value product cancellation. *)
Lemma leibsep_qabs_div_mul : forall x y : Q,
  (~ y == 0%Q) -> Qabs (x / y) * Qabs y == Qabs x.
Proof.
  intros x y H.
  rewrite <- Qabs_Qmult.
  rewrite (leibsep_div_mul x y H).
  reflexivity.
Qed.

(* Multiplication congruence on the left (companion of the Qeq-face
   rewrite normalizer). *)
Lemma leibsep_qmult_wd_l : forall (f a b : Q), a == b -> f * a == f * b.
Proof.
  intros f a b H. rewrite H. reflexivity.
Qed.

(* ---------- Section 9: Niven coefficient bound ---------- *)

(* The coef_niven bound piece (the coefficient core of mission 1, fully
   apply and transitivity shaped). *)
Lemma leibsep_coef_niven_le : forall (q b : Q) (Bq : Q) (n j : nat),
  (1 <= n)%nat ->
  QleT' (Qabs q) Bq ->
  QleT' 1 Bq ->
  QleT' (Qabs (lw0_coef j (lw0_niven_f q b n)))
        (q_pow (Qabs b) n * q_pow Bq (2 * n))%Q.
Proof.
  intros q b Bq n j Hn Hq HBq.
  assert (H0 : QleT' 0 Bq).
  { apply (qleT'_trans 0 1 Bq).
    - apply Qle_to_QleT'. apply Qlt_le_weak. apply QltT_to_Qlt.
      exact (lw0_q_of_nat_lt0T_S 0%nat).
    - exact HBq. }
  assert (Hnz : ~ q_fact n == 0%Q).
  { intro Hc. apply (Qlt_not_eq 0 (q_fact n)
                      (QltT_to_Qlt 0 (q_fact n) (q_fact_pos n))).
    symmetry. exact Hc. }
  assert (Hfold : Qabs (q_pow b n / q_fact n) * q_fact n == Qabs (q_pow b n)).
  { transitivity (Qabs (q_pow b n / q_fact n) * Qabs (q_fact n)).
    - apply leibsep_qmult_wd_l.
      symmetry. apply Qabs_pos. apply Qlt_le_weak. apply QltT_to_Qlt.
      exact (q_fact_pos n).
    - apply (leibsep_qabs_div_mul (q_pow b n) (q_fact n) Hnz). }
  destruct (le_gt_dec n j) as [Hnj | Hjn].
  - (* n at most j: the main branch *)
    assert (Habs : Qabs (lw0_coef j (lw0_niven_f q b n)) ==
                   Qabs ((q_pow b n / q_fact n)
                          * (bpa_binom n (j - n) * q_pow (-1)%Q (j - n)
                              * q_pow q (n - (j - n))))).
    { unfold lw0_niven_f.
      rewrite (lw0_coef_scalar j (q_pow b n / q_fact n)
                 (qpoly_mul (lw0_pi_mono n) (lw0_pi_qminus_pow q n))),
              (lw0_mul_comm (lw0_pi_mono n) (lw0_pi_qminus_pow q n) j),
              (lw0_coef_mul_congr (lw0_pi_qminus_pow q n) (lw0_pi_mono n)
                 (lw0_mono n) (lw0_pi_mono_z_bridge n) j),
              (lw0_mul_comm (lw0_pi_qminus_pow q n) (lw0_mono n) j),
              (lw0_coef_mul_congr (lw0_mono n) (lw0_pi_qminus_pow q n)
                 (lw0_qminus_pow q n) (lw0_pi_qminus_z_bridge q n) j),
              (lw0_coef_mul_mono_ge n j (lw0_qminus_pow q n) Hnj),
              (lw0_coef_qminus_pow n q (j - n)).
      reflexivity. }
    apply (qleT'_trans
            (Qabs (lw0_coef j (lw0_niven_f q b n)))
            (Qabs ((q_pow b n / q_fact n)
                    * (bpa_binom n (j - n) * q_pow (-1)%Q (j - n)
                        * q_pow q (n - (j - n)))))
            (q_pow (Qabs b) n * q_pow Bq (2 * n))).
    { apply (qeq_leT' _ _ (qeq_imp_qeqT _ _ Habs)). }
    { apply Qle_to_QleT'.
      rewrite (Qabs_Qmult (q_pow b n / q_fact n)
                 ((bpa_binom n (j - n) * q_pow (-1)%Q (j - n))
                   * q_pow q (n - (j - n)))),
              (Qabs_Qmult (bpa_binom n (j - n) * q_pow (-1)%Q (j - n))
                 (q_pow q (n - (j - n)))),
              (Qabs_Qmult (bpa_binom n (j - n)) (q_pow (-1)%Q (j - n))),
              (leibsep_qabs_pow_neg1 (j - n)), Qmult_1_r,
              (leibsep_qabs_pow q (n - (j - n))),
              (Qabs_pos (bpa_binom n (j - n))
                 (QleT'_to_Qle _ _ (leibsep_binom_nonneg n (j - n)))).
      (* Qle-side majorization: the product is at most |b|^n times
         Bq^(2n); the middle term takes the post-rewrite real shape
         q_pow (Qabs q) (n-(j-n)) (not the older draft shape
         Qabs (q_pow q k)). *)
      apply (Qle_trans
              _
              (q_pow (Qabs b) n * q_pow Bq (n - (j - n)))
              (q_pow (Qabs b) n * q_pow Bq (2 * n))).
      { apply (Qle_trans
                _
                (Qabs (q_pow b n / q_fact n)
                  * (q_fact n * q_pow (Qabs q) (n - (j - n))))
                (q_pow (Qabs b) n * q_pow Bq (n - (j - n)))).
        { apply (lw0_q_mult_le_l (Qabs (q_pow b n / q_fact n))).
          - apply Qabs_nonneg.
          - apply (Qle_trans
                    (bpa_binom n (j - n) * q_pow (Qabs q) (n - (j - n)))
                    (q_pow (Qabs q) (n - (j - n)) * bpa_binom n (j - n))
                    (q_fact n * q_pow (Qabs q) (n - (j - n)))).
            + apply leibsep_qeq_le. ring.
            + apply (Qle_trans
                      (q_pow (Qabs q) (n - (j - n)) * bpa_binom n (j - n))
                      (q_pow (Qabs q) (n - (j - n)) * q_fact n)
                      (q_fact n * q_pow (Qabs q) (n - (j - n)))).
              * apply (lw0_q_mult_le_l (q_pow (Qabs q) (n - (j - n)))).
                -- apply QleT'_to_Qle. apply q_pow_nonneg.
           apply Qle_to_QleT'. apply Qabs_nonneg.
                -- exact (QleT'_to_Qle _ _
                           (leibsep_binom_le_qfact n (j - n))).
              * apply leibsep_qeq_le. ring. }
        { apply (Qle_trans
                  (Qabs (q_pow b n / q_fact n)
                    * (q_fact n * q_pow (Qabs q) (n - (j - n))))
                  ((Qabs (q_pow b n / q_fact n) * q_fact n)
                    * q_pow (Qabs q) (n - (j - n)))
                  (q_pow (Qabs b) n * q_pow Bq (n - (j - n)))).
          { apply leibsep_qeq_le. ring. }
          { rewrite Hfold.
            rewrite (leibsep_qabs_pow b n).
            apply (lw0_q_mult_le_l (q_pow (Qabs b) n)).
            - apply QleT'_to_Qle. apply q_pow_nonneg.
              apply Qle_to_QleT'. apply Qabs_nonneg.
            - apply QleT'_to_Qle. apply q_pow_mono.
              + apply Qle_to_QleT'. apply Qabs_nonneg.
              + exact Hq. } } }
      { apply (lw0_q_mult_le_l (q_pow (Qabs b) n)).
        - apply QleT'_to_Qle. apply q_pow_nonneg.
          apply Qle_to_QleT'. apply Qabs_nonneg.
        - exact (QleT'_to_Qle _ _
                   (leibsep_q_pow_exp_mono Bq (n - (j - n)) (2 * n) HBq
                      ltac:(lia))). } }
  - (* j below n: the coefficient is zero branch *)
    assert (Hz : lw0_coef j (lw0_niven_f q b n) == 0%Q).
    { unfold lw0_niven_f.
      rewrite (lw0_coef_scalar j (q_pow b n / q_fact n)
                 (qpoly_mul (lw0_pi_mono n) (lw0_pi_qminus_pow q n))),
              (lw0_mul_comm (lw0_pi_mono n) (lw0_pi_qminus_pow q n) j),
              (lw0_coef_mul_congr (lw0_pi_qminus_pow q n) (lw0_pi_mono n)
                 (lw0_mono n) (lw0_pi_mono_z_bridge n) j),
              (lw0_mul_comm (lw0_pi_qminus_pow q n) (lw0_mono n) j),
              (lw0_coef_mul_congr (lw0_mono n) (lw0_pi_qminus_pow q n)
                 (lw0_qminus_pow q n) (lw0_pi_qminus_z_bridge q n) j),
              (lw0_coef_mul_mono_lt n j (lw0_qminus_pow q n) Hjn).
      ring. }
    assert (Haz : Qabs 0%Q == 0%Q) by reflexivity.
    apply (qleT'_trans
            (Qabs (lw0_coef j (lw0_niven_f q b n))) (Qabs 0%Q)
            (q_pow (Qabs b) n * q_pow Bq (2 * n))).
    { apply (qeq_leT' _ _). apply qeq_imp_qeqT. apply Qabs_wd. exact Hz. }
    { apply (qleT'_trans (Qabs 0%Q) 0%Q
              (q_pow (Qabs b) n * q_pow Bq (2 * n))).
      - apply (qeq_leT' _ _ (qeq_imp_qeqT _ _ Haz)).
      - apply leibsep_qpow_mul_nonneg.
        + apply Qle_to_QleT'. apply Qabs_nonneg.
        + exact (q_pow_nonneg Bq (2 * n) H0). }
Qed.

Print Assumptions leibsep_coef_niven_le.
