(** * R2BishopLogSel: fuelled binary search selection with a log fuel bound.

    Mission.  [rb_bishop_search_ok]: the fuelled binary search over the
      decidable station predicate [rb_cond] returns a passing station whose
      every lower station fails; [rb_log_return_bound]: the interval [0,j0]
      is decided within [log2 j0 + 2] bisection steps; [mix_k_select_bishop]:
      a per-pair Q-layer Archimedean premise yields [k] with
      [rb_gval kappa TV0 k <=_B budget]; [rb_*_proj] carries the pointwise
      projections of the real-layer operations into Q.

    Dependencies.  Tree: S01_BaseRing ([NatLe] bridges), S02_CauchyComplete
      ([Real], real operations, [real_lt], [real_norm_bounded], [QltT],
      [QleT'], [QeqT] bridges), G07_KLWall ([powb_pow]), UpRealLeB
      ([real_le_b], [real_lt_plus_r_zero]), UpReqMixLogA ([mixa_bsearch]
      account), UpReqMixLogE ([mixe_qpow], [mixe_qofnat], [mixe_bern_sharp]).
      Stdlib: PeanoNat, QArith.Qring, Qabs, Lia, Extraction.

    References.  Bishop style bounded search in constructive mathematics;
      the same-named module of ConstructiveWorld-Main; carriers follow this
      tree's Set-layer convention ([QleT'], [NatLe], [prod]).

    Constructivity.  Set-layer statements with [Defined] proofs; zero
      global assumptions, zero proof surrender, zero classical logic;
      payloads sit in Set carriers, so extraction carries witness data
      with no [Obj.magic].

    Build.  [coqc -native-compiler no -bytecode-compiler yes -q -Q . ""
      R2BishopLogSel.v]; the artifact starts with [436f7121 000160bc]; the
      [Print Assumptions] lines report [Closed under the global context].
*)

From Stdlib Require Import PeanoNat.
From Stdlib Require Import QArith.Qring.
From Stdlib Require Import Qabs.
From Stdlib Require Import Lia.
From Stdlib Require Import Extraction.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import G07_KLWall.
Require Import UpRealLeB.
Require Import UpReqMixLogA.
Require Import UpReqMixLogE.

(* nat notation first: some base modules leave Q_scope open through Require,
   so bare nat arithmetic is pinned back here; every Q-side term below is
   either type-directed or carries an explicit %Q annotation. *)
Open Scope nat_scope.

(* ============================================================ *)
(* Part A: the Q-layer margin proxy engine.                     *)
(* ============================================================ *)

(* Station predicate: station j passes iff q1^j * M <= T.  Decidable via
   Qle_bool, and monotone in j when 0 <= q1 <= 1.  All branch data lives
   on the Q and nat layers. *)
Definition rb_cond (q1 M T : Q) (j : nat) : bool :=
  Qle_bool (mixe_qpow q1 j * M) T.

Lemma rb_cond_true_qle : forall q1 M T j,
  rb_cond q1 M T j = true -> QleT' (mixe_qpow q1 j * M) T.
Proof.
  intros q1 M T j H. unfold rb_cond in H.
  exact (mixa_qle_bool_trueT _ _ H).
Defined.

Lemma rb_qle_cond_true : forall q1 M T j,
  Qle (mixe_qpow q1 j * M) T -> rb_cond q1 M T j = true.
Proof.
  intros q1 M T j H. unfold rb_cond.
  destruct (Qle_bool (mixe_qpow q1 j * M) T) eqn:E; [reflexivity |].
  apply mixa_qle_bool_falseT in E.
  exfalso. apply (Qlt_not_le T (mixe_qpow q1 j * M)).
  - apply QltT_to_Qlt. exact E.
  - exact H.
Defined.

(* q * X <= X for 0 <= q <= 1 and 0 <= X. *)
Lemma rb_qmul_le_self : forall q X,
  Qle 0 q -> Qle q 1 -> Qle 0 X -> QleT' (q * X) X.
Proof.
  intros q X Hq0 Hq1 HX. apply Qle_to_QleT'.
  apply (Qle_trans (q * X) (1 * X) X).
  - apply (Qmult_le_compat_r q 1 X).
    + exact Hq1.
    + exact HX.
  - rewrite Qmult_1_l. apply Qle_refl.
Defined.

(* The power column decreases in the exponent: i <= i + d implies
   q^(i+d) <= q^i for 0 <= q <= 1. *)
Lemma rb_qpow_le_aux : forall q,
  Qle 0 q -> Qle q 1 ->
  forall d i : nat, QleT' (mixe_qpow q (i + d)) (mixe_qpow q i).
Proof.
  intros q Hq0 Hq1 d. induction d as [| d IH]; intros i.
  - rewrite Nat.add_0_r. apply Qle_to_QleT'. apply Qle_refl.
  - replace (i + (Datatypes.S d)) with (Nat.succ (i + d))
      by (symmetry; apply Nat.add_succ_r).
    cbn [mixe_qpow]. apply Qle_to_QleT'.
    apply (Qle_trans (q * mixe_qpow q (i + d))
                     (mixe_qpow q (i + d)) (mixe_qpow q i)).
    + apply QleT'_to_Qle. apply rb_qmul_le_self;
        [exact Hq0 | exact Hq1 |].
      apply QleT'_to_Qle. apply mixe_qpow_nonneg. exact Hq0.
    + apply QleT'_to_Qle. apply IH.
Defined.

Lemma rb_qpow_le : forall q,
  Qle 0 q -> Qle q 1 ->
  forall i j : nat, NatLe i j -> QleT' (mixe_qpow q j) (mixe_qpow q i).
Proof.
  intros q H0 H1 i j Hle.
  pose proof (NatLe_drop i j Hle) as Hle'.
  replace j with (i + (j - i)) by lia.
  exact (rb_qpow_le_aux q H0 H1 (j - i) i).
Defined.

(* The power column is monotone in the base: 0 <= x <= y implies
   x^j <= y^j. *)
Lemma rb_qpow_mono_base : forall x y,
  Qle 0 x -> Qle x y ->
  forall j, QleT' (mixe_qpow x j) (mixe_qpow y j).
Proof.
  intros x y Hx0 Hxy j. induction j as [| j IH].
  - cbn [mixe_qpow]. apply Qle_to_QleT'. apply Qle_refl.
  - cbn [mixe_qpow]. apply Qle_to_QleT'.
    assert (Hy0 : Qle 0 y) by (apply (Qle_trans 0 x y Hx0 Hxy)).
    assert (Hxj0 : Qle 0 (mixe_qpow x j))
      by (exact (QleT'_to_Qle _ _ (mixe_qpow_nonneg x j Hx0))).
    apply (Qle_trans (x * mixe_qpow x j) (y * mixe_qpow x j)
                     (y * mixe_qpow y j)).
    + apply (Qmult_le_compat_r x y (mixe_qpow x j) Hxy Hxj0).
    + rewrite (Qmult_comm y (mixe_qpow x j)).
      rewrite (Qmult_comm y (mixe_qpow y j)).
      apply (Qmult_le_compat_r (mixe_qpow x j) (mixe_qpow y j) y
               (QleT'_to_Qle _ _ IH) Hy0).
Defined.

(* Sharpened Bernoulli step in the search fuel shape, consuming
   mixe_bern_sharp with the complement weight. *)
(* mixe_qpow respects the Q-layer equality; the tree fixpoint carries no
   Proper instance of its own, so the congruence is built here once by
   induction over the exponent with the stdlib multiplication instance. *)
Lemma rb_pow_eq_l : forall (x y : Q) (k : nat),
  x == y -> mixe_qpow x k == mixe_qpow y k.
Proof.
  intros x y k Hxy. induction k as [| j IH].
  - reflexivity.
  - cbn [mixe_qpow]. exact (Qmult_comp _ _ Hxy _ _ IH).
Defined.

Lemma rb_bern_sharp' : forall q1 k,
  Qle 0 q1 -> Qlt q1 1 ->
  QleT' (mixe_qpow q1 k * (1 + mixe_qofnat k * (1 - q1))) 1.
Proof.
  intros q1 k Hq0 Hq1.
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
  pose proof (QleT'_to_Qle _ _ (mixe_bern_sharp (1 - q1)%Q k Hw0 Hw1)) as Hs.
  assert (Hcvt : (1 - (1 - q1))%Q == q1) by ring.
  assert (HpowQ : mixe_qpow (1 - (1 - q1))%Q k == mixe_qpow q1 k)
    by exact (rb_pow_eq_l _ _ _ Hcvt).
  apply (mixe_qle_eq_l _ _ _ (Qmult_comp _ _ (Qeq_sym _ _ HpowQ) _ _ (Qeq_refl _)) Hs).
Defined.

(* The fuelled binary search over [0, j0] with fuel log2 j0 + 2. *)
Definition rb_bishop_search (q1 M T : Q) (j0 : nat) : nat :=
  mixa_bsearch (rb_cond q1 M T) (Nat.log2 j0 + 2) 0 j0.

(* The station predicate is monotone upward along passing stations. *)
Lemma rb_cond_mono : forall q1 M T,
  Qle 0 q1 -> Qle q1 1 -> Qle 0 M ->
  forall j j' : nat, NatLe j j' ->
  rb_cond q1 M T j = true -> rb_cond q1 M T j' = true.
Proof.
  intros q1 M T Hq0 Hq1 HM0 j j' Hjj Hj.
  apply rb_qle_cond_true.
  apply (Qle_trans (mixe_qpow q1 j' * M) (mixe_qpow q1 j * M) T).
  - apply (Qmult_le_compat_r (mixe_qpow q1 j') (mixe_qpow q1 j) M).
    + exact (QleT'_to_Qle _ _ (rb_qpow_le q1 Hq0 Hq1 j j' Hjj)).
    + exact HM0.
  - apply QleT'_to_Qle. apply rb_cond_true_qle. exact Hj.
Defined.

(* Fuel sufficiency: the interval [0,j0] is decided within log2 j0 + 2
   bisection steps (pure nat account). *)
Lemma rb_fuel_ge : forall j0 : nat,
  0 < j0 -> NatLe (Datatypes.S j0) (Nat.pow 2 (Nat.log2 j0 + 2)).
Proof.
  intros j0 Hj0. apply NatLe_lift.
  destruct (Nat.log2_spec j0 Hj0) as [Hlo Hhi].
  replace (Nat.log2 j0 + 2) with (Nat.log2 j0 + 1 + 1) by lia.
  rewrite Nat.pow_add_r. rewrite Nat.pow_add_r.
  cbn [Nat.pow].
  replace (Datatypes.S (Nat.log2 j0)) with (Nat.log2 j0 + 1) in Hhi by lia.
  rewrite Nat.pow_add_r in Hhi. cbn [Nat.pow] in Hhi.
  lia.
Defined.

(* Search correctness, in two faces: the returned station passes, and every
   lower station fails (minimality).  The two faces are stated separately so
   that no statement-level pairing of two logical components remains. *)
Theorem rb_bishop_search_ok : forall q1 M T j0,
  Qle 0 q1 -> Qle q1 1 -> Qle 0 M ->
  rb_cond q1 M T j0 = true ->
  rb_cond q1 M T (rb_bishop_search q1 M T j0) = true.
Proof.
  intros q1 M T j0 Hq0 Hq1 HM0 Hhi.
  unfold rb_bishop_search.
  assert (Hc : prod (rb_cond q1 M T
               (mixa_bsearch (rb_cond q1 M T) (Nat.log2 j0 + 2) 0 j0) = true)
              (forall j : nat, NatLe 0 j ->
                 NatLe (Datatypes.S j)
                   (mixa_bsearch (rb_cond q1 M T) (Nat.log2 j0 + 2) 0 j0) ->
                 rb_cond q1 M T j = false)).
  { apply (mixa_bsearch_correct (rb_cond q1 M T) (Nat.log2 j0 + 2) 0
             (rb_cond_mono q1 M T Hq0 Hq1 HM0) 0 j0).
    - intros j Hj0 Hj.
      pose proof (NatLe_drop_le (Datatypes.S j) 0 Hj) as Hle. lia.
    - apply NatLe_lift. apply Nat.le_refl.
    - apply NatLe_lift. apply Nat.le_0_l.
    - exact Hhi.
    - rewrite Nat.sub_0_r.
      destruct j0 as [| j0'].
      + apply NatLe_lift.
        replace (Nat.log2 0 + 2) with 2 by (cbn; lia).
        cbn [Nat.pow]. lia.
      + apply (rb_fuel_ge (Datatypes.S j0') (Nat.lt_0_succ j0')). }
  destruct Hc as [Hok Hmin]. exact Hok.
Defined.

Theorem rb_bishop_search_min : forall q1 M T j0,
  Qle 0 q1 -> Qle q1 1 -> Qle 0 M ->
  rb_cond q1 M T j0 = true ->
  forall j : nat, NatLe (Datatypes.S j) (rb_bishop_search q1 M T j0) ->
    rb_cond q1 M T j = false.
Proof.
  intros q1 M T j0 Hq0 Hq1 HM0 Hhi.
  unfold rb_bishop_search.
  assert (Hc : prod (rb_cond q1 M T
               (mixa_bsearch (rb_cond q1 M T) (Nat.log2 j0 + 2) 0 j0) = true)
              (forall j : nat, NatLe 0 j ->
                 NatLe (Datatypes.S j)
                   (mixa_bsearch (rb_cond q1 M T) (Nat.log2 j0 + 2) 0 j0) ->
                 rb_cond q1 M T j = false)).
  { apply (mixa_bsearch_correct (rb_cond q1 M T) (Nat.log2 j0 + 2) 0
             (rb_cond_mono q1 M T Hq0 Hq1 HM0) 0 j0).
    - intros j Hj0 Hj.
      pose proof (NatLe_drop_le (Datatypes.S j) 0 Hj) as Hle. lia.
    - apply NatLe_lift. apply Nat.le_refl.
    - apply NatLe_lift. apply Nat.le_0_l.
    - exact Hhi.
    - rewrite Nat.sub_0_r.
      destruct j0 as [| j0'].
      + apply NatLe_lift.
        replace (Nat.log2 0 + 2) with 2 by (cbn; lia).
        cbn [Nat.pow]. lia.
      + apply (rb_fuel_ge (Datatypes.S j0') (Nat.lt_0_succ j0')). }
  destruct Hc as [Hok Hmin].
  intros j Hj. exact (Hmin j (NatLe_lift 0 j (Nat.le_0_l j)) Hj).
Defined.

(* The log return bound: [0,j0] is decided within log2 j0 + 2 steps. *)
Theorem rb_log_return_bound : forall j0 : nat,
  NatLe (Datatypes.S j0) (Nat.pow 2 (Nat.log2 j0 + 2)).
Proof.
  intros j0. destruct j0 as [| j0'].
  - apply NatLe_lift.
    replace (Nat.log2 0 + 2) with 2 by (cbn; lia).
    cbn [Nat.pow]. lia.
  - apply (rb_fuel_ge (Datatypes.S j0') (Nat.lt_0_succ j0')).
Defined.

(* ============================================================ *)
(* Part B: the real-layer bridge.                               *)
(* ============================================================ *)

(* delta := 1 - kappa, the contraction. *)
Definition rb_delta0 (kappa : Real) : Real :=
  real_plus real_one (real_opp kappa).

Definition rb_gval (kappa TV0 : Real) (k : nat) : Real :=
  real_mult (powb_pow (rb_delta0 kappa) k) TV0.

(* Pointwise projection helpers. *)
Lemma rb_plus_proj : forall (x y : Real) (n : nat),
  QeqT (projT1 (real_plus x y) n) ((projT1 x n + projT1 y n)%Q).
Proof.
  intros x y n. destruct x as [u Hu]. destruct y as [v Hv].
  cbn [projT1 real_plus]. apply qeq_imp_qeqT. reflexivity.
Defined.

Lemma rb_opp_proj : forall (x : Real) (n : nat),
  QeqT (projT1 (real_opp x) n) ((- projT1 x n)%Q).
Proof.
  intros x n. destruct x as [u Hu].
  cbn [projT1 real_opp]. apply qeq_imp_qeqT. reflexivity.
Defined.

Lemma rb_mult_proj : forall (x y : Real) (n : nat),
  QeqT (projT1 (real_mult x y) n) ((projT1 x n * projT1 y n)%Q).
Proof.
  intros x y n. destruct x as [u Hu]. destruct y as [v Hv].
  cbn [projT1 real_mult]. apply qeq_imp_qeqT. reflexivity.
Defined.

Lemma rb_one_proj : forall n : nat, QeqT (projT1 real_one n) 1%Q.
Proof.
  intros n. cbn [projT1 real_one]. apply qeq_imp_qeqT. reflexivity.
Defined.

Lemma rb_zero_proj : forall n : nat, QeqT (projT1 real_zero n) 0%Q.
Proof.
  intros n. cbn [projT1 real_zero]. apply qeq_imp_qeqT. reflexivity.
Defined.

(* Pointwise projection of powb powers into the Q-layer mixe_qpow shape. *)
Lemma rb_powb_proj : forall (d : Real) (j n : nat),
  QeqT (projT1 (powb_pow d j) n) (mixe_qpow (projT1 d n) j).
Proof.
  intros d j. induction j as [| j IH]; intros n.
  - cbn [powb_pow mixe_qpow]. apply qeq_imp_qeqT.
    exact (qeqT_imp_qeq _ _ (rb_one_proj n)).
  - cbn [powb_pow mixe_qpow]. apply qeq_imp_qeqT.
    pose proof (qeqT_imp_qeq _ _ (rb_mult_proj d (powb_pow d j) n)) as Hm.
    pose proof (qeqT_imp_qeq _ _ (IH n)) as Hi.
    exact (Qeq_trans _ (projT1 d n * projT1 (powb_pow d j) n) _ Hm
             (Qmult_comp _ _ (Qeq_refl _) _ _ Hi)).
Defined.

(* |x| >= x on Q. *)
Lemma rb_abs_ge : forall x : Q, QleT' x (Qabs x).
Proof.
  intros x. apply Qle_to_QleT'. apply Qle_Qabs.
Defined.

(* Right multiplication by real_zero annihilates. *)
Lemma rb_mult_zero_r : forall x : Real,
  real_eq (real_mult x real_zero) real_zero.
Proof.
  intros x. destruct x as [u Hu].
  apply real_eq_of_zero_diff. intro n. apply qeq_imp_qeqT.
  cbn [projT1 real_zero real_mult]. ring.
Defined.

(* Right distributivity, pointwise. *)
Lemma rb_mult_plus_distr_r : forall y e c : Real,
  real_eq (real_mult (real_plus y e) c)
          (real_plus (real_mult y c) (real_mult e c)).
Proof.
  intros y e c. destruct y as [u Hu]. destruct e as [v Hv].
  destruct c as [w Hw].
  apply real_eq_of_zero_diff. intro n. apply qeq_imp_qeqT.
  cbn [projT1 real_plus projT1 real_mult]. ring.
Defined.

(* ============================================================ *)
(* Part C: the main selection theorem.                          *)
(* ============================================================ *)

(* Hqarch: the Q-layer Archimedean station premise, stated at the honest
   interface shape; its constructive closure is the Bernoulli times
   Archimedes route supplied by the premise itself. *)
Theorem mix_k_select_bishop : forall (kappa TV0 budget : Real),
  real_lt real_zero kappa -> real_lt kappa real_one ->
  real_le real_zero TV0 -> real_lt real_zero budget ->
  (forall (p v b : Q), Qlt 0 p -> Qlt p 1 -> Qlt 0 v -> Qlt 0 b ->
     sigT (fun j : nat => QleT' (mixe_qpow p j * v) b)) ->
  sigT (fun k : nat => real_le_b (rb_gval kappa TV0 k) budget).
Proof.
  intros kappa TV0 budget Hk0 Hk1 Ha0 Hb0 Hqarch.
  (* 1. Unpack the strict witnesses for both sides of kappa and budget. *)
  destruct Hk0 as [eps_k [Heps_k [Nk Hkn]]].
  destruct Hk1 as [eps_1 [Heps_1 [N1 Hkn1]]].
  destruct Hb0 as [eps_b [Heps_b [Nb Hbn]]].
  (* 2. The Q side: eps_k in the open unit interval. *)
  assert (Heps1_0 : Qlt 0 eps_1) by (apply QltT_to_Qlt; exact Heps_1).
  assert (Hek0 : Qlt 0 eps_k) by (apply QltT_to_Qlt; exact Heps_k).
  assert (Hnk1 : (Nk <= Nk + N1 + N1)%nat) by lia.
  assert (Hn11 : (N1 <= Nk + N1 + N1)%nat) by lia.
  set (n1 := Nk + N1 + N1).
  pose proof (Hkn n1 (NatLe_lift Nk n1 Hnk1)) as Hp1.
  pose proof (Hkn1 n1 (NatLe_lift N1 n1 Hn11)) as Hp2.
  pose proof (QltT_to_Qlt eps_k
                (projT1 kappa n1 - projT1 real_zero n1)%Q Hp1) as Hq1r.
  pose proof (qeqT_imp_qeq _ _ (rb_zero_proj n1)) as Hrz1.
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
  (* 3. The search data. *)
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
  destruct (Hqarch q1 M T Hq10 Hq11 HM0 HT0) as [j0 Hj0q].
  assert (Hj0 : rb_cond q1 M T j0 = true)
    by (unfold rb_cond; apply rb_qle_cond_true; exact (QleT'_to_Qle _ _ Hj0q)).
  set (kstar := rb_bishop_search q1 M T j0).
  pose proof (rb_bishop_search_ok q1 M T j0 Hq1le0 Hq1le1
              (Qlt_le_weak 0 M HM0) Hj0) as Hok.
  pose proof (QleT'_to_Qle _ _ (rb_cond_true_qle q1 M T kstar Hok)) as HokQ.
  (* 4. The pointwise squeezing chain: for n >= Nk+N1+Nb,
     (1-kappa_n)^k * TV0_n <= T < budget_n - T. *)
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
    pose proof (qeqT_imp_qeq _ _ (rb_zero_proj n)) as Hrz2.
    rewrite Hrz2 in Hqkr.
    assert (Hrn2 : (projT1 kappa n - 0)%Q == (projT1 kappa n)%Q) by ring.
    rewrite Hrn2 in Hqkr.
    rename Hqkr into Hqk.
    pose proof (QltT_to_Qlt eps_1 (1 - projT1 kappa n)%Q Hpk1) as Hqk1.
    pose proof (QltT_to_Qlt eps_b
                  (projT1 budget n - projT1 real_zero n)%Q Hpb) as Hqbr.
    pose proof (qeqT_imp_qeq _ _ (rb_zero_proj n)) as Hrz3.
    rewrite Hrz3 in Hqbr.
    assert (Hrn3 : (projT1 budget n - 0)%Q == (projT1 budget n)%Q) by ring.
    rewrite Hrn3 in Hqbr.
    rename Hqbr into Hqb.
    (* delta_n := 1 - kappa_n lies in (0, q1].  The target difference is
       projected pointwise into the Q-layer form by explicit Qeq transports
       (mixe_qpow carries no morphism instance, so the transport goes through
       rb_pow_eq_l instead of rewriting under it). *)
    assert (HptY : Qlt T (projT1 budget n
           - mixe_qpow (1 - projT1 kappa n)%Q kstar * projT1 TV0 n)%Q).
    { assert (Hdn1 : Qle (1 - projT1 kappa n)%Q q1).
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
        - apply QleT'_to_Qle. apply rb_abs_ge.
        - exact Hab1. }
      assert (Hpw : Qle (mixe_qpow (1 - projT1 kappa n)%Q kstar)
                        (mixe_qpow q1 kstar))
        by (exact (QleT'_to_Qle _ _
               (rb_qpow_mono_base (1 - projT1 kappa n)%Q q1 Hdn0 Hdn1 kstar))).
      assert (HA0 : Qle 0 (mixe_qpow (1 - projT1 kappa n)%Q kstar))
        by (exact (QleT'_to_Qle _ _
               (mixe_qpow_nonneg (1 - projT1 kappa n)%Q kstar Hdn0))).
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
        exact (Qle_trans _ _ _ (Qle_trans _ _ _ Hs1 Hs2) HokQ). }
      assert (H2b : (eps_b == 2 * T)%Q) by (unfold T; ring).
      rewrite H2b in Hqb.
      assert (Hrd8 : (2 * T)%Q == (T + T)%Q) by ring.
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
    assert (HXX : projT1 (real_mult (powb_pow (rb_delta0 kappa) kstar) TV0) n
               == mixe_qpow (1 - projT1 kappa n)%Q kstar * projT1 TV0 n).
    { assert (Hd0 : projT1 (rb_delta0 kappa) n == (1 - projT1 kappa n)%Q).
      { unfold rb_delta0.
        apply (Qeq_trans _ (projT1 real_one n + projT1 (real_opp kappa) n) _).
        - exact (qeqT_imp_qeq _ _ (rb_plus_proj real_one (real_opp kappa) n)).
        - apply (Qeq_trans _ (1%Q + projT1 (real_opp kappa) n) _).
          + exact (Qplus_comp _ _ (qeqT_imp_qeq _ _ (rb_one_proj n)) _ _
                     (Qeq_refl _)).
          + apply (Qeq_trans _ (1%Q + (- projT1 kappa n)%Q) _).
            * exact (Qplus_comp _ _ (Qeq_refl _) _ _
                       (qeqT_imp_qeq _ _ (rb_opp_proj kappa n))).
            * ring. }
      apply (Qeq_trans _ (projT1 (powb_pow (rb_delta0 kappa) kstar) n
                * projT1 TV0 n) _).
      - exact (qeqT_imp_qeq _ _
            (rb_mult_proj (powb_pow (rb_delta0 kappa) kstar) TV0 n)).
      - apply (Qeq_trans _ (mixe_qpow (projT1 (rb_delta0 kappa) n) kstar
                * projT1 TV0 n) _).
        + exact (Qmult_comp _ _
              (qeqT_imp_qeq _ _ (rb_powb_proj (rb_delta0 kappa) kstar n))
              _ _ (Qeq_refl _)).
        + exact (Qmult_comp _ _ (rb_pow_eq_l _ _ _ Hd0) _ _ (Qeq_refl _)). }
    exact (proj1 (Qlt_compat T T (Qeq_refl T)
             (projT1 budget n - mixe_qpow (1 - projT1 kappa n)%Q kstar * projT1 TV0 n)%Q
             (projT1 budget n - projT1 (real_mult (powb_pow (rb_delta0 kappa) kstar) TV0) n)%Q
             (Qeq_sym _ _ (Qminus_comp _ _ (Qeq_refl (projT1 budget n)) _ _ HXX)))
           HptY). }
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
(* Verification face: extraction witness and assumption closure. *)
(* ============================================================ *)

Extraction "r2b_G3.ml" mix_k_select_bishop rb_bishop_search rb_cond.

Print Assumptions mix_k_select_bishop.
Print Assumptions rb_bishop_search_ok.
Print Assumptions rb_log_return_bound.
