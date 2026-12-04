(* ========================================================================= *)
(* Module   : R2BishopLogSel                                                *)
(* Mission. Bishop-style logarithmic binary search selector for geometric   *)
(*            decay bounds: fuel-bounded search correctness                 *)
(*            (rb_bishop_search_ok), logarithmic step bound                 *)
(*            (rb_log_return_bound), pointwise real projection helpers      *)
(*            (rb_*_proj), and the main k-selection theorem                 *)
(*            (mix_k_select_bishop) into Bishop-style real inequality.      *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete (Real, QltT, QleT',       *)
(*            QeqT, NatLe), LW0LeibWindow (leiblw_Id), UpRealLeB            *)
(*            (real_le_b), G07_KLWall (powb_pow), UpReqMixLogE (mixe_qpow,  *)
(*            mixe_qpow_nonneg, mixe_bern_sharp, mixe_qofnat);              *)
(*            Stdlib PeanoNat, QArith.Qring, Qabs, Lia.                     *)
(* References. E. Bishop, Foundations of Constructive Analysis (bounded     *)
(*            search and constructive selection principles).                *)
(* Constructivity. All definitions, lemmas, and theorems are Set-carried    *)
(*            (QltT/QleT'/QeqT/NatLe/leiblw_Id/prod/sigT/real_le_b) and     *)
(*            closed transparently with Defined; zero axioms, zero admits,  *)
(*            zero classical logic, zero Prop statements or embedded Prop   *)
(*            components in Set carriers.                                   *)
(* Build. coqc -native-compiler no -q -Q <tree root> "" R2BishopLogSel.v.   *)
(* ========================================================================= *)

From Stdlib Require Import PeanoNat.
From Stdlib Require Import QArith.Qring.
From Stdlib Require Import Qabs.
From Stdlib Require Import Lia.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import LW0LeibWindow.
Require Import UpRealLeB.
Require Import G07_KLWall.
Require Import UpReqMixLogE.

(* Prefer nat_scope for bare arithmetic; Q expressions use %Q or expected types. *)
Open Scope nat_scope.

(* ============================================================ *)
(* Part A: Rational margin proxy and binary search engine       *)
(* ============================================================ *)

(* Decidable margin proxy: index j passes iff q1^j * M <= T. *)
Definition rb_cond (q1 M T : Q) (j : nat) : bool :=
  Qle_bool (mixe_qpow q1 j * M) T.

Lemma rb_cond_true_qle : forall q1 M T j,
  leiblw_Id (rb_cond q1 M T j) true -> QleT' (mixe_qpow q1 j * M) T.
Proof.
  intros q1 M T j H. unfold rb_cond in H.
  apply Qle_to_QleT'. apply Qle_bool_iff. destruct H. reflexivity.
Defined.

Lemma rb_qle_cond_true : forall q1 M T j,
  QleT' (mixe_qpow q1 j * M) T -> leiblw_Id (rb_cond q1 M T j) true.
Proof.
  intros q1 M T j H. apply leiblw_id_eq. unfold rb_cond.
  apply Qle_bool_iff. exact (QleT'_to_Qle _ _ H).
Defined.

(* Scaling by q in [0, 1] does not increase a nonnegative rational X. *)
Lemma rb_qmul_le_self : forall q X,
  QleT' 0 q -> QleT' q 1 -> QleT' 0 X -> QleT' (q * X) X.
Proof.
  intros q X Hq0 Hq1 HX. apply Qle_to_QleT'.
  apply (Qle_trans (q * X) (1 * X) X).
  - apply (Qmult_le_compat_r q 1 X).
    + exact (QleT'_to_Qle _ _ Hq1).
    + exact (QleT'_to_Qle _ _ HX).
  - rewrite Qmult_1_l. apply Qle_refl.
Defined.

(* Monotonicity of powers in the exponent: i <= j -> q^j <= q^i for 0 <= q <= 1. *)
Lemma rb_qpow_le_aux : forall q,
  QleT' 0 q -> QleT' q 1 ->
  forall d i : nat, QleT' (mixe_qpow q (i + d)) (mixe_qpow q i).
Proof.
  intros q Hq0 Hq1 d. induction d as [| d IH]; intros i.
  - apply Qle_to_QleT'. rewrite Nat.add_0_r. apply Qle_refl.
  - apply Qle_to_QleT'.
    replace (i + (Datatypes.S d)) with (Nat.succ (i + d)) by (symmetry; apply Nat.add_succ_r).
    cbn [mixe_qpow].
    apply (Qle_trans (q * mixe_qpow q (i + d)) (mixe_qpow q (i + d)) (mixe_qpow q i)).
    + apply QleT'_to_Qle. apply rb_qmul_le_self; [exact Hq0 | exact Hq1 |].
      apply mixe_qpow_nonneg. exact (QleT'_to_Qle _ _ Hq0).
    + exact (QleT'_to_Qle _ _ (IH i)).
Defined.

Lemma rb_qpow_le : forall q,
  QleT' 0 q -> QleT' q 1 ->
  forall i j : nat, NatLe i j -> QleT' (mixe_qpow q j) (mixe_qpow q i).
Proof.
  intros q H0 H1 i j H.
  assert (Hle : Nat.le i j) by exact (NatLe_drop i j H).
  replace j with (i + (j - i)) by lia.
  apply rb_qpow_le_aux; assumption.
Defined.

(* Monotonicity of powers in the base: 0 <= x <= y -> x^j <= y^j. *)
Lemma rb_qpow_mono_base : forall x y,
  QleT' 0 x -> QleT' x y ->
  forall j, QleT' (mixe_qpow x j) (mixe_qpow y j).
Proof.
  intros x y Hx0 Hxy j.
  assert (Hx0' : Qle 0 x) by exact (QleT'_to_Qle _ _ Hx0).
  assert (Hxy' : Qle x y) by exact (QleT'_to_Qle _ _ Hxy).
  apply Qle_to_QleT'. induction j as [| j IH].
  - cbn [mixe_qpow]. apply Qle_refl.
  - cbn [mixe_qpow].
    assert (Hy0 : Qle 0 y) by (apply (Qle_trans 0 x y Hx0' Hxy')).
    assert (Hxj0 : Qle 0 (mixe_qpow x j))
      by (apply QleT'_to_Qle; apply mixe_qpow_nonneg; exact Hx0').
    apply (Qle_trans (x * mixe_qpow x j) (y * mixe_qpow x j)
                     (y * mixe_qpow y j)).
    + apply (Qmult_le_compat_r x y (mixe_qpow x j) Hxy' Hxj0).
    + rewrite (Qmult_comm y (mixe_qpow x j)).
      rewrite (Qmult_comm y (mixe_qpow y j)).
      apply (Qmult_le_compat_r (mixe_qpow x j) (mixe_qpow y j) y IH Hy0).
Defined.

(* Sharpened Bernoulli inequality in product form (no Qinv). *)
Lemma rb_bern_sharp' : forall q1 k,
  QleT' 0 q1 -> QltT q1 1 ->
  QleT' (mixe_qpow q1 k * (1 + mixe_qofnat k * (1 - q1))) 1.
Proof.
  intros q1 k Hq0t Hq1t.
  assert (Hq0 : Qle 0 q1) by exact (QleT'_to_Qle _ _ Hq0t).
  assert (Hq1 : Qlt q1 1) by exact (QltT_to_Qlt _ _ Hq1t).
  assert (Hw0s : Qlt 0 (1 - q1)%Q) by (exact (proj1 (Qlt_minus_iff q1 1) Hq1)).
  assert (Hw0 : Qle 0 (1 - q1)%Q) by (apply (Qlt_le_weak 0%Q (1 - q1)%Q); exact Hw0s).
  assert (Hw1 : Qle (1 - q1)%Q 1).
  { pose proof (Qopp_le_compat 0%Q q1 Hq0) as H1.
    pose proof (Qplus_le_compat (- q1)%Q (- 0)%Q 1%Q 1%Q H1 (Qle_refl 1%Q)) as H2.
    assert (Hrc11 : (- q1 + 1)%Q == (1 - q1)%Q) by ring.
    rewrite Hrc11 in H2.
    assert (Hrc12 : (- 0 + 1)%Q == 1%Q) by ring.
    rewrite Hrc12 in H2.
    exact H2. }
  apply Qle_to_QleT'.
  pose proof (QleT'_to_Qle _ _ (mixe_bern_sharp (1 - q1)%Q k Hw0 Hw1)) as Hs.
  assert (Hpow_eq : mixe_qpow (1 - (1 - q1))%Q k == mixe_qpow q1 k).
  { clear Hs. induction k as [| k' IHk]; [apply Qeq_refl | cbn [mixe_qpow]; rewrite IHk; ring]. }
  assert (Hlhs : (mixe_qpow q1 k * (1 + mixe_qofnat k * (1 - q1)))%Q
                 == (mixe_qpow (1 - (1 - q1))%Q k * (1 + mixe_qofnat k * (1 - q1)))%Q).
  { rewrite Hpow_eq. apply Qeq_refl. }
  rewrite Hlhs. exact Hs.
Defined.

(* Fuel-bounded binary search for the least index in [lo, hi] where test holds. *)
Fixpoint rb_bsearch (test : nat -> bool) (f lo hi : nat) : nat :=
  match f with
  | Datatypes.O => lo
  | Datatypes.S f' =>
      if Nat.eqb lo hi then lo
      else
        if test (Nat.div2 (Nat.add lo hi))
        then rb_bsearch test f' lo (Nat.div2 (Nat.add lo hi))
        else rb_bsearch test f' (Datatypes.S (Nat.div2 (Nat.add lo hi))) hi
  end.

Lemma rb_bsearch_correct : forall (test : nat -> bool) (f lo0 : nat),
  (forall a b : nat, NatLe a b -> leiblw_Id (test a) true -> leiblw_Id (test b) true) ->
  forall lo hi : nat,
  (forall j : nat, NatLe lo0 j -> NatLe (Datatypes.S j) lo -> leiblw_Id (test j) false) ->
  NatLe lo0 lo -> NatLe lo hi -> leiblw_Id (test hi) true ->
  NatLe (Datatypes.S (Nat.sub hi lo)) (Nat.pow 2 f) ->
  prod (leiblw_Id (test (rb_bsearch test f lo hi)) true)
       (forall j : nat, NatLe lo0 j ->
         NatLe (Datatypes.S j) (rb_bsearch test f lo hi) -> leiblw_Id (test j) false).
Proof.
  intros test f. induction f as [| f IH]; intros lo0 Hmono lo hi Hbelow
    Hlo0 Hlo Hhi Hfuel.
  - assert (Hlo' : Nat.le lo hi) by exact (NatLe_drop_le lo hi Hlo).
    assert (Hfuel' : Nat.le (Datatypes.S (Nat.sub hi lo)) 1)
      by exact (NatLe_drop_le _ _ Hfuel).
    assert (Elo : lo = hi) by lia.
    cbn [rb_bsearch]. subst lo.
    split; [exact Hhi | exact Hbelow].
  - assert (Hlo0' : Nat.le lo0 lo) by exact (NatLe_drop_le lo0 lo Hlo0).
    assert (Hlo' : Nat.le lo hi) by exact (NatLe_drop_le lo hi Hlo).
    assert (Hfuel' : Nat.le (Datatypes.S (Nat.sub hi lo)) (Nat.pow 2 (Datatypes.S f)))
      by exact (NatLe_drop_le _ _ Hfuel).
    cbn [rb_bsearch]. destruct (Nat.eqb lo hi) eqn:Eeq.
    + apply Nat.eqb_eq in Eeq. subst lo.
      split; [exact Hhi | exact Hbelow].
    + apply Nat.eqb_neq in Eeq.
      assert (Hlt : Nat.lt lo hi) by lia.
      assert (Hd2 : Nat.div2 (Nat.add lo hi) = Nat.div (Nat.add lo hi) 2)
        by apply Nat.div2_div.
      pose proof (Nat.div_mod (Nat.add lo hi) 2 (Nat.neq_succ_0 1)) as Hdm.
      pose proof (Nat.mod_upper_bound (Nat.add lo hi) 2 (Nat.neq_succ_0 1)) as Hmod.
      set (mid := Nat.div2 (Nat.add lo hi)).
      assert (Hmid_lo : Nat.le lo mid) by (unfold mid; rewrite Hd2; lia).
      assert (Hmid_hi : Nat.lt mid hi) by (unfold mid; rewrite Hd2; lia).
      assert (Hpow : Nat.pow 2 (Datatypes.S f) = 2 * Nat.pow 2 f) by (cbn [Nat.pow]; lia).
      destruct (test mid) eqn:Emid.
      * apply (IH lo0 Hmono lo mid Hbelow Hlo0
                 (NatLe_lift _ _ Hmid_lo) (leiblw_id_eq _ Emid)).
        apply NatLe_lift. unfold mid in *; rewrite Hd2 in *; lia.
      * apply (IH lo0 Hmono (Datatypes.S mid) hi).
        -- intros j Hj0 Hjlt.
           assert (Hjle : Nat.le j mid) by (pose proof (NatLe_drop_le _ _ Hjlt); lia).
           destruct (test j) eqn:Ej.
           ++ pose proof (Hmono j mid (NatLe_lift _ _ Hjle) (leiblw_id_eq _ Ej)) as Hm.
              exfalso. assert (Htf : false = true) by (rewrite <- Emid; destruct Hm; reflexivity).
              discriminate.
           ++ exact (leiblw_eq_id bool _ false eq_refl).
        -- apply NatLe_lift. lia.
        -- apply NatLe_lift. lia.
        -- exact Hhi.
        -- apply NatLe_lift. unfold mid in *; rewrite Hd2 in *; lia.
Defined.

(* Logarithmic binary search on [0, j0] with fuel log2(j0) + 2. *)
Definition rb_bishop_search (q1 M T : Q) (j0 : nat) : nat :=
  rb_bsearch (rb_cond q1 M T) (Nat.log2 j0 + 2) 0 j0.

(* Upward closure of the margin proxy predicate. *)
Lemma rb_cond_mono : forall q1 M T,
  QleT' 0 q1 -> QleT' q1 1 -> QleT' 0 M ->
  forall j j' : nat, NatLe j j' ->
  leiblw_Id (rb_cond q1 M T j) true -> leiblw_Id (rb_cond q1 M T j') true.
Proof.
  intros q1 M T Hq0 Hq1 HM0 j j' Hjj Hj.
  apply rb_qle_cond_true. apply Qle_to_QleT'.
  apply (Qle_trans (mixe_qpow q1 j' * M) (mixe_qpow q1 j * M) T).
  - apply (Qmult_le_compat_r (mixe_qpow q1 j') (mixe_qpow q1 j) M).
    + exact (QleT'_to_Qle _ _ (rb_qpow_le q1 Hq0 Hq1 j j' Hjj)).
    + exact (QleT'_to_Qle _ _ HM0).
  - exact (QleT'_to_Qle _ _ (rb_cond_true_qle q1 M T j Hj)).
Defined.

(* Fuel sufficiency: resolving [0, j0] takes at most log2(j0) + 2 bisection steps. *)
Lemma rb_fuel_ge : forall j0 : nat,
  NatLe 1 j0 -> NatLe (Datatypes.S j0) (Nat.pow 2 (Nat.log2 j0 + 2)).
Proof.
  intros j0 Hj0t. apply NatLe_lift.
  assert (Hj0 : 0 < j0) by (pose proof (NatLe_drop 1 j0 Hj0t); lia).
  destruct (Nat.log2_spec j0 Hj0) as [Hlo Hhi].
  replace (Nat.log2 j0 + 2) with (Nat.log2 j0 + 1 + 1) by lia.
  rewrite Nat.pow_add_r. rewrite Nat.pow_add_r.
  cbn [Nat.pow].
  replace (Datatypes.S (Nat.log2 j0)) with (Nat.log2 j0 + 1) in Hhi by lia.
  rewrite Nat.pow_add_r in Hhi. cbn [Nat.pow] in Hhi.
  lia.
Defined.

(* Search correctness: returned index passes and all smaller indices fail. *)
Theorem rb_bishop_search_ok : forall q1 M T j0,
  QleT' 0 q1 -> QleT' q1 1 -> QleT' 0 M ->
  leiblw_Id (rb_cond q1 M T j0) true ->
  prod (leiblw_Id (rb_cond q1 M T (rb_bishop_search q1 M T j0)) true)
       (forall j : nat, NatLe (Datatypes.S j) (rb_bishop_search q1 M T j0) ->
          leiblw_Id (rb_cond q1 M T j) false).
Proof.
  intros q1 M T j0 Hq0 Hq1 HM0 Hhi.
  unfold rb_bishop_search.
  destruct (rb_bsearch_correct (rb_cond q1 M T) (Nat.log2 j0 + 2) 0
              (rb_cond_mono q1 M T Hq0 Hq1 HM0)
              0 j0
              (fun j _ Hjlt =>
                 False_rect _ (Nat.nle_succ_0 j (NatLe_drop _ _ Hjlt)))
              (NatLe_refl 0)
              (NatLe_lift 0 j0 (Nat.le_0_l j0))
              Hhi
              (NatLe_lift _ _ (eq_ind_r (fun m => Nat.le (Datatypes.S m) (Nat.pow 2 (Nat.log2 j0 + 2)))
                (NatLe_drop _ _
                  (match j0 as n return NatLe (Datatypes.S n) (Nat.pow 2 (Nat.log2 n + 2)) with
                   | 0 => NatLe_lift 1 4 (le_S _ _ (le_S _ _ (le_S _ _ (le_n 1))))
                   | Datatypes.S j0' => rb_fuel_ge (Datatypes.S j0') (NatLe_lift 1 (Datatypes.S j0') (Nat.lt_0_succ j0'))
                   end))
                (Nat.sub_0_r j0)))) as [Hok Hmin].
  split.
  - exact Hok.
  - intros j Hj.
    exact (Hmin j (NatLe_lift 0 j (Nat.le_0_l j)) Hj).
Defined.

(* Logarithmic return bound: interval [0, j0] is resolved in log2(j0) + 2 steps. *)
Theorem rb_log_return_bound : forall j0 : nat,
  NatLe (Datatypes.S j0) (Nat.pow 2 (Nat.log2 j0 + 2)).
Proof.
  intros j0. destruct j0 as [| j0'].
  - apply NatLe_lift.
    replace (Nat.log2 0 + 2) with 2 by (cbn; lia).
    cbn [Nat.pow]. lia.
  - apply (rb_fuel_ge (Datatypes.S j0')).
    apply NatLe_lift. lia.
Defined.

(* ============================================================ *)
(* Part B: Real-layer bridge and pointwise projections          *)
(* ============================================================ *)

(* Contraction factor delta := 1 - kappa. *)
Definition rb_delta0 (kappa : Real) : Real :=
  real_plus real_one (real_opp kappa).

Definition rb_gval (kappa TV0 : Real) (k : nat) : Real :=
  real_mult (powb_pow (rb_delta0 kappa) k) TV0.

(* Pointwise projection helpers. *)
Lemma rb_plus_proj : forall (x y : Real) (n : nat),
  QeqT (projT1 (real_plus x y) n) (projT1 x n + projT1 y n)%Q.
Proof.
  intros x y n. apply qeq_imp_qeqT.
  destruct x as [u Hu]. destruct y as [v Hv].
  cbn [projT1 real_plus]. reflexivity.
Defined.

Lemma rb_opp_proj : forall (x : Real) (n : nat),
  QeqT (projT1 (real_opp x) n) (- projT1 x n)%Q.
Proof.
  intros x n. apply qeq_imp_qeqT.
  destruct x as [u Hu].
  cbn [projT1 real_opp]. reflexivity.
Defined.

Lemma rb_mult_proj : forall (x y : Real) (n : nat),
  QeqT (projT1 (real_mult x y) n) (projT1 x n * projT1 y n)%Q.
Proof.
  intros x y n. apply qeq_imp_qeqT.
  destruct x as [u Hu]. destruct y as [v Hv].
  cbn [projT1 real_mult]. reflexivity.
Defined.

Lemma rb_one_proj : forall n : nat, QeqT (projT1 real_one n) 1%Q.
Proof. intros n. apply qeq_imp_qeqT. cbn [projT1 real_one]. reflexivity. Defined.

Lemma rb_zero_proj : forall n : nat, QeqT (projT1 real_zero n) 0%Q.
Proof. intros n. apply qeq_imp_qeqT. cbn [projT1 real_zero]. reflexivity. Defined.

(* Pointwise projection of real power powb_pow into rational power mixe_qpow. *)
Lemma rb_powb_proj : forall (d : Real) (j n : nat),
  QeqT (projT1 (powb_pow d j) n) (mixe_qpow (projT1 d n) j).
Proof.
  intros d j. induction j as [| j IH]; intros n; apply qeq_imp_qeqT.
  - cbn [powb_pow]. rewrite (qeqT_imp_qeq _ _ (rb_one_proj n)).
    cbn [mixe_qpow]. apply Qeq_refl.
  - cbn [powb_pow]. rewrite (qeqT_imp_qeq _ _ (rb_mult_proj _ _ n)).
    rewrite (qeqT_imp_qeq _ _ (IH n)).
    cbn [mixe_qpow]. ring.
Defined.

(* Rational absolute value upper bound: x <= |x|. *)
Lemma rb_abs_ge : forall x : Q, QleT' x (Qabs x).
Proof.
  intros x. apply Qle_to_QleT'.
  destruct (Qlt_le_dec 0 x) as [Hpos | Hneg].
  - pose proof (Qabs_pos x (Qlt_le_weak 0 x Hpos)) as Heq.
    rewrite Heq. apply Qle_refl.
  - destruct (Qlt_le_dec x 0) as [Hlt | Hge].
    + pose proof (Qabs_neg x Hneg) as Heq.
      rewrite Heq.
      pose proof (Qopp_le_compat x 0%Q Hneg) as H1.
      assert (Hrd1 : (- 0)%Q == 0%Q) by ring.
      rewrite Hrd1 in H1.
      apply (Qle_trans x 0%Q (- x)%Q Hneg H1).
    + assert (Heqx : x == 0%Q) by (apply Qle_antisym; [exact Hneg | exact Hge]).
      rewrite Heqx. rewrite (Qabs_pos 0%Q (Qle_refl 0%Q)). apply Qle_refl.
Defined.

(* Right multiplication by zero. *)
Lemma rb_mult_zero_r : forall x : Real,
  real_eq (real_mult x real_zero) real_zero.
Proof.
  intros x. destruct x as [u Hu].
  apply real_eq_of_zero_diff. intro n.
  apply qeq_imp_qeqT. cbn [projT1 real_mult real_zero]. ring.
Defined.

(* Right distributivity of real multiplication over addition. *)
Lemma rb_mult_plus_distr_r : forall y e c : Real,
  real_eq (real_mult (real_plus y e) c)
          (real_plus (real_mult y c) (real_mult e c)).
Proof.
  intros y e c. destruct y as [u Hu]. destruct e as [v Hv].
  destruct c as [w Hw].
  apply real_eq_of_zero_diff. intro n.
  apply qeq_imp_qeqT. cbn [projT1 real_mult real_plus]. ring.
Defined.

(* ============================================================ *)
(* Part C: Main k-selection theorem                             *)
(* ============================================================ *)

(* Given kappa in (0, 1), TV0 >= 0, budget > 0, and a rational Archimedean
   decay witness Hqarch, constructs k such that (1 - kappa)^k * TV0 <=_B budget. *)
Theorem mix_k_select_bishop : forall (kappa TV0 budget : Real),
  real_lt real_zero kappa -> real_lt kappa real_one ->
  real_le real_zero TV0 -> real_lt real_zero budget ->
  (forall (p v b : Q), QltT 0 p -> QltT p 1 -> QltT 0 v -> QltT 0 b ->
     sigT (fun j : nat => QleT' (mixe_qpow p j * v) b)) ->
  sigT (fun k : nat => real_le_b (rb_gval kappa TV0 k) budget).
Proof.
  intros kappa TV0 budget Hk0 Hk1 Ha0 Hb0 Hqarch.
  (* 1. Unpack strict real witnesses for kappa and budget. *)
  destruct Hk0 as [eps_k [Heps_k [Nk Hkn]]].
  destruct Hk1 as [eps_1 [Heps_1 [N1 Hkn1]]].
  destruct Hb0 as [eps_b [Heps_b [Nb Hbn]]].
  (* 2. Rational side: eps_k in (0, 1). *)
  assert (Heps1_0 : Qlt 0 eps_1) by (apply QltT_to_Qlt; exact Heps_1).
  assert (Hek0 : Qlt 0 eps_k) by (apply QltT_to_Qlt; exact Heps_k).
  assert (Hnk1 : (Nk <= Nk + N1 + N1)%nat) by lia.
  assert (Hn11 : (N1 <= Nk + N1 + N1)%nat) by lia.
  set (n1 := Nk + N1 + N1).
  pose proof (Hkn n1 (NatLe_lift Nk n1 Hnk1)) as Hp1.
  pose proof (Hkn1 n1 (NatLe_lift N1 n1 Hn11)) as Hp2.
  pose proof (QltT_to_Qlt eps_k
                (projT1 kappa n1 - projT1 real_zero n1)%Q Hp1) as Hq1r.
  assert (Hrz1 : (projT1 real_zero n1)%Q == 0%Q)
    by exact (qeqT_imp_qeq _ _ (rb_zero_proj n1)).
  rewrite Hrz1 in Hq1r.
  assert (Hrn1 : (projT1 kappa n1 - 0)%Q == (projT1 kappa n1)%Q) by ring.
  rewrite Hrn1 in Hq1r.
  rename Hq1r into Hq1.
  pose proof (QltT_to_Qlt eps_1 (1 - projT1 kappa n1)%Q Hp2) as Hq2.
  assert (Hek1 : Qlt eps_k 1).
  { assert (Hmid : Qlt (projT1 kappa n1) (1 - eps_1)%Q).
    { apply (proj2 (Qlt_minus_iff (projT1 kappa n1) (1 - eps_1)%Q)).
      assert (Hcc : ((1 - eps_1) + - projT1 kappa n1)%Q
                    == ((1 - projT1 kappa n1) + - eps_1)%Q) by ring.
      rewrite Hcc.
      exact (proj1 (Qlt_minus_iff eps_1 (1 - projT1 kappa n1)%Q) Hq2). }
    assert (Hlt1 : Qlt (1 - eps_1)%Q 1).
    { apply (proj2 (Qlt_minus_iff (1 - eps_1)%Q 1)).
      assert (Hc : (1 + - (1 - eps_1))%Q == eps_1) by ring.
      rewrite Hc. exact Heps1_0. }
    exact (Qlt_trans eps_k (1 - eps_1)%Q 1
             (Qlt_trans eps_k (projT1 kappa n1) (1 - eps_1)%Q Hq1 Hmid) Hlt1). }
  (* 3. Search parameters. *)
  set (q1 := (1 - eps_k)%Q).
  assert (Hq10 : Qlt 0 q1) by (exact (proj1 (Qlt_minus_iff eps_k 1) Hek1)).
  assert (Hq11 : Qlt q1 1).
  { unfold q1.
    apply (proj2 (Qlt_minus_iff (1 - eps_k)%Q 1)).
    assert (Hc : (1 + - (1 - eps_k))%Q == eps_k) by ring.
    rewrite Hc. exact Hek0. }
  assert (Hq1le0 : Qle 0 q1) by (apply (Qlt_le_weak 0%Q q1); exact Hq10).
  assert (Hq1le1 : Qle q1 1) by (apply (Qlt_le_weak q1 1); exact Hq11).
  assert (Heps_b0 : Qlt 0 eps_b) by (apply QltT_to_Qlt; exact Heps_b).
  set (T := (eps_b * (1#2))%Q).
  assert (HT0 : Qlt 0 T).
  { unfold T. apply (Qmult_lt_0_compat eps_b (1#2)%Q).
    - exact Heps_b0.
    - unfold Qlt. cbn. lia. }
  destruct (real_norm_bounded TV0) as [M [HMt HM]].
  assert (HM0 : Qlt 0 M) by (apply QltT_to_Qlt; exact HMt).
  destruct (Hqarch q1 M T
              (Qlt_to_QltT _ _ Hq10) (Qlt_to_QltT _ _ Hq11)
              (Qlt_to_QltT _ _ HM0) (Qlt_to_QltT _ _ HT0)) as [j0 Hj0q].
  pose proof (rb_qle_cond_true q1 M T j0 Hj0q) as Hj0.
  set (kstar := rb_bishop_search q1 M T j0).
  destruct (rb_bishop_search_ok q1 M T j0
              (Qle_to_QleT' _ _ Hq1le0) (Qle_to_QleT' _ _ Hq1le1)
              (Qle_to_QleT' _ _ (Qlt_le_weak 0 M HM0)) Hj0) as [Hok_id _].
  pose proof (QleT'_to_Qle _ _ (rb_cond_true_qle q1 M T kstar Hok_id)) as Hok.
  (* 4. Pointwise sandwich for n >= Nk + N1 + Nb. *)
  assert (Hpt : forall n : nat, (Nk + N1 + Nb <= n)%nat ->
    Qlt T (projT1 budget n
           - projT1 (real_mult (powb_pow (rb_delta0 kappa) kstar) TV0) n)%Q).
  { intros n Hn.
    assert (Hna : (Nk <= n)%nat) by (clear - Hn n; lia).
    assert (Hnb : (Nb <= n)%nat) by (clear - Hn n; lia).
    assert (Hn1 : (N1 <= n)%nat) by (clear - Hn n; lia).
    pose proof (Hkn n (NatLe_lift Nk n Hna)) as Hpk.
    pose proof (Hkn1 n (NatLe_lift N1 n Hn1)) as Hpk1.
    pose proof (Hbn n (NatLe_lift Nb n Hnb)) as Hpb.
    pose proof (QltT_to_Qlt eps_k
                  (projT1 kappa n - projT1 real_zero n)%Q Hpk) as Hqkr.
    assert (Hrz2 : (projT1 real_zero n)%Q == 0%Q)
      by exact (qeqT_imp_qeq _ _ (rb_zero_proj n)).
    rewrite Hrz2 in Hqkr.
    assert (Hrn2 : (projT1 kappa n - 0)%Q == (projT1 kappa n)%Q) by ring.
    rewrite Hrn2 in Hqkr.
    rename Hqkr into Hqk.
    pose proof (QltT_to_Qlt eps_1 (1 - projT1 kappa n)%Q Hpk1) as Hqk1.
    pose proof (QltT_to_Qlt eps_b
                  (projT1 budget n - projT1 real_zero n)%Q Hpb) as Hqbr.
    assert (Hrz3 : (projT1 real_zero n)%Q == 0%Q)
      by exact (qeqT_imp_qeq _ _ (rb_zero_proj n)).
    rewrite Hrz3 in Hqbr.
    assert (Hrn3 : (projT1 budget n - 0)%Q == (projT1 budget n)%Q) by ring.
    rewrite Hrn3 in Hqbr.
    rename Hqbr into Hqb.
    rewrite (qeqT_imp_qeq _ _ (rb_mult_proj _ _ n)).
    rewrite (qeqT_imp_qeq _ _ (rb_powb_proj _ _ n)).
    assert (Hd_eq : projT1 (rb_delta0 kappa) n == (1 - projT1 kappa n)%Q).
    { unfold rb_delta0.
      rewrite (qeqT_imp_qeq _ _ (rb_plus_proj _ _ n)).
      rewrite (qeqT_imp_qeq _ _ (rb_one_proj n)).
      rewrite (qeqT_imp_qeq _ _ (rb_opp_proj _ n)). ring. }
    assert (Hpow_d : mixe_qpow (projT1 (rb_delta0 kappa) n) kstar
                     == mixe_qpow (1 - projT1 kappa n)%Q kstar).
    { clear - Hd_eq. induction kstar as [| k' IHk]; [apply Qeq_refl | cbn [mixe_qpow]; apply Qmult_comp; [exact Hd_eq | exact IHk]]. }
    rewrite Hpow_d.
    assert (Hdn1 : Qle (1 - projT1 kappa n)%Q q1).
    { unfold q1.
      pose proof (Qopp_le_compat eps_k (projT1 kappa n)
                    (Qlt_le_weak eps_k (projT1 kappa n) Hqk)) as H1.
      pose proof (Qplus_le_compat 1%Q 1%Q (- projT1 kappa n)%Q (- eps_k)%Q
                    (Qle_refl 1%Q) H1) as H2.
      assert (Hrd6 : (1 + - projT1 kappa n)%Q == (1 - projT1 kappa n)%Q) by ring.
      rewrite Hrd6 in H2.
      assert (Hrd7 : (1 + - eps_k)%Q == (1 - eps_k)%Q) by ring.
      rewrite Hrd7 in H2.
      exact H2. }
    assert (Hdn0 : Qle 0 (1 - projT1 kappa n)%Q).
    { apply (Qlt_le_weak 0%Q (1 - projT1 kappa n)%Q).
      apply (Qlt_trans 0%Q eps_1 (1 - projT1 kappa n)%Q Heps1_0 Hqk1). }
    pose proof (QleT'_to_Qle (Qabs (projT1 TV0 n)) M (HM n)) as Hab1.
    assert (Hab : Qle (projT1 TV0 n) M).
    { apply (Qle_trans (projT1 TV0 n) (Qabs (projT1 TV0 n)) M).
      - exact (QleT'_to_Qle _ _ (rb_abs_ge (projT1 TV0 n))).
      - exact Hab1. }
    assert (Hpw : Qle (mixe_qpow (1 - projT1 kappa n)%Q kstar)
                      (mixe_qpow q1 kstar))
      by (apply QleT'_to_Qle; apply rb_qpow_mono_base;
          apply Qle_to_QleT'; assumption).
    assert (HA0 : Qle 0 (mixe_qpow (1 - projT1 kappa n)%Q kstar))
      by (apply QleT'_to_Qle; apply mixe_qpow_nonneg; exact Hdn0).
    assert (HMge : Qle 0 M) by (apply (Qlt_le_weak 0%Q M); exact HM0).
    assert (Hx : Qle (mixe_qpow (1 - projT1 kappa n)%Q kstar * projT1 TV0 n) T).
    { assert (Hs1 : Qle (mixe_qpow (1 - projT1 kappa n)%Q kstar * projT1 TV0 n)
                        (mixe_qpow (1 - projT1 kappa n)%Q kstar * M)).
      { rewrite (Qmult_comm (mixe_qpow (1 - projT1 kappa n)%Q kstar)
                            (projT1 TV0 n)).
        rewrite (Qmult_comm (mixe_qpow (1 - projT1 kappa n)%Q kstar) M).
        apply (Qmult_le_compat_r (projT1 TV0 n) M
                 (mixe_qpow (1 - projT1 kappa n)%Q kstar) Hab HA0). }
      assert (Hs2 : Qle (mixe_qpow (1 - projT1 kappa n)%Q kstar * M)
                        (mixe_qpow q1 kstar * M)).
      { apply (Qmult_le_compat_r (mixe_qpow (1 - projT1 kappa n)%Q kstar)
                 (mixe_qpow q1 kstar) M Hpw HMge). }
      exact (Qle_trans _ _ _ (Qle_trans _ _ _ Hs1 Hs2) Hok). }
    assert (H2b : (eps_b == 2 * T)%Q) by (unfold T; ring).
    rewrite H2b in Hqb.
    assert (HTb : Qlt T (projT1 budget n - T)%Q).
    { apply (proj2 (Qlt_minus_iff T (projT1 budget n - T)%Q)).
      assert (Hqb2 : (0 < projT1 budget n + - (2 * T))%Q).
      { exact (proj1 (Qlt_minus_iff (2 * T)%Q (projT1 budget n)%Q) Hqb). }
      assert (Hrq : ((projT1 budget n - T) + - T)%Q
                    == (projT1 budget n + - (2 * T))%Q) by ring.
      rewrite Hrq. exact Hqb2. }
    apply (Qlt_le_trans T (projT1 budget n - T)%Q
            (projT1 budget n
             - mixe_qpow (1 - projT1 kappa n)%Q kstar * projT1 TV0 n)%Q).
    - exact HTb.
    - unfold Qminus.
      apply (Qplus_le_compat (projT1 budget n) (projT1 budget n)
               (Qopp T)
               (Qopp (mixe_qpow (1 - projT1 kappa n)%Q kstar * projT1 TV0 n))
               (Qle_refl (projT1 budget n))).
      + apply (Qopp_le_compat
                 (mixe_qpow (1 - projT1 kappa n)%Q kstar * projT1 TV0 n) T).
        exact Hx. }
  (* 5. Strict bound -> Bishop-style inequality conclusion. *)
  exists kstar. unfold rb_gval, real_le_b. intros e He.
  apply (real_lt_trans
           (real_mult (powb_pow (rb_delta0 kappa) kstar) TV0)
           budget (real_plus budget e)).
  - exists T. split.
    + apply Qlt_to_QltT. exact HT0.
    + exists (Nk + N1 + Nb). intros n Hn. apply NatLe_drop in Hn.
      apply Qlt_to_QltT. apply (Hpt n Hn).
  - apply real_lt_plus_r_zero. exact He.
Defined.

(* ============================================================ *)
(* Section Audit: assumption audit                              *)
(* ============================================================ *)

Print Assumptions rb_bishop_search_ok.
Print Assumptions rb_log_return_bound.
Print Assumptions mix_k_select_bishop.
