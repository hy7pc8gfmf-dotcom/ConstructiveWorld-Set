(* ========================================================================= *)
(* Module   : UpReqDyadicLog                                               *)
(* Mission. Constructive ln envelope layer on the dyadic grid: two-sided   *)
(*            envelopes for ln(2^j) and ln(-2^(j+1)) (width 2*j*t2 n, all  *)
(*            scaling through evd_le_b_mult_pos_l, bypassing the log_seq   *)
(*            bridge), the rate modulus dyd_axis_rate, the shift identity  *)
(*            ln(m/2^k) = ln m - k*ln 2 (the ln-m segment keeps its fixed  *)
(*            width (b-a), recorded as such), the family anchor            *)
(*            ln(2^j*(1+t)) (axis segment + fixed t*t segment), and the    *)
(*            witness ln(3/2) in [1/4,1/2].                                *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp,               *)
(*            S07_RealSetoidExpLog, UpRealLeB, UpReqConstEnvelope,         *)
(*            UpReqEnvelopeDual; Stdlib QArith, ZArith, Arith, Lia.        *)
(* References. Statement faces and section structure from the same-name    *)
(*            ConstructiveWorld-Main baseline module; predicate faces      *)
(*            moved to the decidable Set forms QltT/QeqT/QleT' with        *)
(*            qltT_eq_compat transport and the QeqT projection lemmas      *)
(*            consumed by the qeqT_imp_qeq + setoid_replace + ring idiom.  *)
(* Constructivity. Zero Prop statements: every face is Set-carried         *)
(*            (real_le_b/real_lt/real_eq, QltT/QeqT/QleT', sigT witnesses, *)
(*            NatLe tail premises; no Prop atom inside a Set carrier);     *)
(*            Prop reasoning stays inside proof bodies on Q only. Every    *)
(*            proof ends Defined (transparent, extractable Set data);      *)
(*            there is no pure-Prop bridge face here, so no opaque         *)
(*            closures are used at all. Zero axioms, zero skipped          *)
(*            obligations, zero classical steps; the tail prints one       *)
(*            Print Assumptions per theorem, all Closed.                   *)
(* Build. coqc -native-compiler no -q -Q <Set Live root> ""                *)
(*            UpReqDyadicLog.v (this directory as workdir).                *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qring.
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith Lia.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
Require Import UpRealLeB.
Require Import UpReqConstEnvelope.
Require Import UpReqEnvelopeDual.

(* ============================================================ *)
(* Section 0: self-built kernel (le_b algebra and constant-real   *)
(* reshapes; all pointwise scratch work)                          *)
(* ============================================================ *)

(* QeqT symmetry (from the == symmetry through the stdlib bridge). *)
Lemma dyd_qeqT_sym : forall x y : Q, QeqT x y -> QeqT y x.
Proof.
  intros x y H. apply qeq_imp_qeqT. apply Qeq_sym. exact (qeqT_imp_qeq _ _ H).
Defined.

(* The constant 1/2 as a transparent Cauchy real (the real_one recipe). *)
Definition dyd_half : Real.
Proof.
  exists (fun _ => (1#2)%Q).
  intros eps Heps. exists 0%nat. intros m n Hm Hn.
  unfold QltT, Qlt_bool.
  assert (H0lt : Qlt 0 eps) by (apply QltT_to_Qlt; exact Heps).
  assert (Hcmp0 : Qcompare 0 eps = Lt) by (apply Qlt_alt; exact H0lt).
  assert (Hz : Qabs ((1#2)%Q - (1#2)%Q) == 0)
    by (apply qeqT_imp_qeq; apply q_abs_self_zero).
  assert (Hcmp : Qcompare (Qabs ((1#2)%Q - (1#2)%Q)) eps = Lt).
  { assert (Hc1 : Qcompare (Qabs ((1#2)%Q - (1#2)%Q)) eps = Qcompare 0 eps)
      by (exact (Qcompare_comp (Qabs ((1#2)%Q - (1#2)%Q)) 0 Hz eps eps
                                (Qeq_refl eps))).
    rewrite Hc1. exact Hcmp0. }
  rewrite Hcmp. reflexivity.
Defined.

(* Positivity of the constant real 1/2 and of the rational 1/2. *)
Lemma dyd_half_pos : real_lt real_zero dyd_half.
Proof.
  exists ((1#4)%Q). split.
  - apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden]. lia.
  - exists 0%nat. intros n Hn. apply Qlt_to_QltT.
    setoid_replace (projT1 dyd_half n) with (1#2)%Q by reflexivity.
    unfold Qlt; simpl; lia.
Defined.

Lemma dyd_half_Qpos : QltT 0 (1#2)%Q.
Proof. apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden]. lia. Defined.

Lemma dyd_const_pos_Q_S : forall j : nat, QltT 0 (Z.of_nat (Nat.succ j) # 1).
Proof.
  intro j. apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden].
  rewrite Z.mul_0_l. repeat rewrite Z.mul_1_r.
  rewrite Nat2Z.inj_succ.
  change (Z.succ (Z.of_nat j)) with (Z.of_nat j + 1)%Z.
  pose proof (Nat2Z.is_nonneg j). lia.
Defined.

(* le_b reflexivity (degenerate j = 0 / k = 0 branches). *)
Lemma dyd_le_b_refl : forall x : Real, real_le_b x x.
Proof. intro x. apply real_le_to_le_b. apply real_le_refl. Defined.

(* Constant-real arithmetic reshapes. *)
Lemma dyd_mult_const_eq : forall a b : Q,
  real_eq (real_mult (real_const a) (real_const b)) (real_const (a * b)%Q).
Proof.
  intros a b. apply real_eq_of_zero_diff. intro n. apply qeq_imp_qeqT.
  cbn [projT1 real_mult real_const]. ring.
Defined.

Lemma dyd_plus_const_eq : forall a b : Q,
  real_eq (real_plus (real_const a) (real_const b)) (real_const (a + b)%Q).
Proof.
  intros a b. apply real_eq_of_zero_diff. intro n. apply qeq_imp_qeqT.
  cbn [projT1 real_plus real_const]. ring.
Defined.

Lemma dyd_opp_const_eq : forall q : Q,
  real_eq (real_opp (real_const q)) (real_const (- q)%Q).
Proof.
  intro q. apply real_eq_of_zero_diff. intro n. apply qeq_imp_qeqT.
  cbn [projT1 real_opp real_const]. ring.
Defined.

Lemma dyd_mult_opp_r : forall (c : Q) (x : Real),
  real_eq (real_mult (real_const c) (real_opp x))
          (real_opp (real_mult (real_const c) x)).
Proof.
  intros c x. apply real_eq_of_zero_diff. intro n. apply qeq_imp_qeqT.
  setoid_replace (projT1 (real_mult (real_const c) (real_opp x)) n)
    with (projT1 (real_const c) n * projT1 (real_opp x) n)
    by (apply qeqT_imp_qeq; apply real_mult_proj).
  setoid_replace (projT1 (real_opp x) n) with (- projT1 x n)
    by (apply qeqT_imp_qeq; apply real_opp_proj).
  try setoid_replace (projT1 (real_const c) n) with c by reflexivity.
  setoid_replace (projT1 (real_opp (real_mult (real_const c) x)) n)
    with (- projT1 (real_mult (real_const c) x) n)
    by (apply qeqT_imp_qeq; apply real_opp_proj).
  setoid_replace (projT1 (real_mult (real_const c) x) n)
    with (projT1 (real_const c) n * projT1 x n)
    by (apply qeqT_imp_qeq; apply real_mult_proj).
  try setoid_replace (projT1 (real_const c) n) with c by reflexivity.
  ring.
Defined.

(* le_b transport pair (bases: real_lt_eq_lt / real_eq_lt_lt). *)
Lemma dyd_le_b_eq_r : forall x y y' : Real,
  real_le_b x y -> real_eq y y' -> real_le_b x y'.
Proof.
  intros x y y' H Hyy'. unfold real_le_b. intros eps Heps.
  apply (real_lt_eq_lt x (real_plus y eps) (real_plus y' eps)).
  - apply H. exact Heps.
  - apply (RealSetoid.real_eq_plus_compat y eps y' eps Hyy' (real_eq_refl eps)).
Defined.

Lemma dyd_le_b_eq_l : forall x x' y : Real,
  real_le_b x y -> real_eq x x' -> real_le_b x' y.
Proof.
  intros x x' y H Hxx'. unfold real_le_b. intros eps Heps.
  apply (real_eq_lt_lt x' x (real_plus y eps)).
  - apply real_eq_sym. exact Hxx'.
  - apply H. exact Heps.
Defined.

(* Negation flip (pointwise ring identity). *)
Lemma dyd_le_b_opp_flip : forall x y : Real,
  real_le_b x y -> real_le_b (real_opp y) (real_opp x).
Proof.
  intros x y H. unfold real_le_b in H. intros eps Heps.
  destruct (H eps Heps) as [e [He [N HN]]].
  exists e. split.
  - exact He.
  - exists N. intros n Hn. specialize (HN n Hn).
    apply (qltT_eq_compat_r
             (projT1 (real_plus (real_opp x) eps) n - projT1 (real_opp y) n)%Q
             (projT1 (real_plus y eps) n - projT1 x n)%Q).
    + apply qeq_imp_qeqT.
      setoid_replace (projT1 (real_plus (real_opp x) eps) n)
        with (projT1 (real_opp x) n + projT1 eps n)
        by (apply qeqT_imp_qeq; apply real_plus_proj).
      setoid_replace (projT1 (real_opp x) n) with (- projT1 x n)
        by (apply qeqT_imp_qeq; apply real_opp_proj).
      setoid_replace (projT1 (real_opp y) n) with (- projT1 y n)
        by (apply qeqT_imp_qeq; apply real_opp_proj).
      setoid_replace (projT1 (real_plus y eps) n)
        with (projT1 y n + projT1 eps n)
        by (apply qeqT_imp_qeq; apply real_plus_proj).
      ring.
    + exact HN.
Defined.

(* plus compatibility for le_b (Bishop order addition; the eps/2 mechanism  *)
(* goes through the self-built transparent dyd_half). *)
Lemma dyd_le_b_plus_compat : forall a b c d : Real,
  real_le_b a b -> real_le_b c d -> real_le_b (real_plus a c) (real_plus b d).
Proof.
  intros a b c d H1 H2. unfold real_le_b in *. intros eps Heps.
  assert (Hh : real_lt real_zero (real_mult eps dyd_half))
    by (apply (real_mult_positive eps dyd_half Heps dyd_half_pos)).
  pose proof (H1 (real_mult eps dyd_half) Hh) as HL.
  pose proof (H2 (real_mult eps dyd_half) Hh) as HR.
  apply (real_lt_eq_lt (real_plus a c)
           (real_plus (real_plus b (real_mult eps dyd_half))
                      (real_plus d (real_mult eps dyd_half)))
           (real_plus (real_plus b d) eps)).
  - apply (real_lt_plus_compat a (real_plus b (real_mult eps dyd_half))
                                c (real_plus d (real_mult eps dyd_half)) HL HR).
  - apply real_eq_of_zero_diff. intro n. apply qeq_imp_qeqT.
    setoid_replace (projT1 (real_plus (real_plus b (real_mult eps dyd_half))
                                      (real_plus d (real_mult eps dyd_half))) n)
      with (projT1 (real_plus b (real_mult eps dyd_half)) n
              + projT1 (real_plus d (real_mult eps dyd_half)) n)
      by (apply qeqT_imp_qeq; apply real_plus_proj).
    setoid_replace (projT1 (real_plus (real_plus b d) eps) n)
      with (projT1 (real_plus b d) n + projT1 eps n)
      by (apply qeqT_imp_qeq; apply real_plus_proj).
    setoid_replace (projT1 (real_plus b (real_mult eps dyd_half)) n)
      with (projT1 b n + projT1 (real_mult eps dyd_half) n)
      by (apply qeqT_imp_qeq; apply real_plus_proj).
    setoid_replace (projT1 (real_plus d (real_mult eps dyd_half)) n)
      with (projT1 d n + projT1 (real_mult eps dyd_half) n)
      by (apply qeqT_imp_qeq; apply real_plus_proj).
    setoid_replace (projT1 (real_plus b d) n) with (projT1 b n + projT1 d n)
      by (apply qeqT_imp_qeq; apply real_plus_proj).
    setoid_replace (projT1 (real_mult eps dyd_half) n)
      with (projT1 eps n * projT1 dyd_half n)
      by (apply qeqT_imp_qeq; apply real_mult_proj).
    try setoid_replace (projT1 dyd_half n) with (1#2)%Q by reflexivity.
    ring.
Defined.

(* ============================================================ *)
(* Section 1: axis pieces (kernel): two-sided ln(2^j) envelopes,  *)
(* both directions                                               *)
(* ============================================================ *)

Definition t2 (n : nat) : Q := 1 / (Z.of_nat (2 * n + 2) # 1).

Definition dyd_ln2 : Real := c3e_ln2_real.

Definition dyd_axis (j : nat) : Real :=
  real_mult (real_const (Z.of_nat j # 1)) dyd_ln2.

Definition dyd_axis_neg (j : nat) : Real :=
  real_mult (real_const (Z.of_nat (Nat.succ j) # 1)) (real_opp dyd_ln2).

(* Positive axis: the j*[lo2,hi2] envelope with width 2*j*t2 n (the true   *)
(* c3e_env_ln2 scaling). *)
Theorem dyd_ln_env_pos : forall (j n : nat),
  sigT (fun lo : Q => sigT (fun hi : Q =>
    And (real_le_b (real_const lo) (dyd_axis j))
        (And (real_le_b (dyd_axis j) (real_const hi))
             (QeqT (hi - lo) (2 * ((Z.of_nat j # 1) * t2 n)))))).
Proof.
  intros j n.
  destruct (c3e_env_ln2 n) as [lo2 [hi2 [Hlo [Hhi Hw]]]].
  destruct j as [|j'].
  - (* degenerate j = 0: 0*ln2 as the constant 0, the [0,0] envelope *)
    exists ((Z.of_nat 0 # 1) * lo2)%Q. exists ((Z.of_nat 0 # 1) * hi2)%Q.
    assert (Hax0 : forall q : Q,
               real_eq (real_const ((Z.of_nat 0 # 1) * q)%Q) (dyd_axis 0)).
    { intro q. apply real_eq_of_zero_diff. intro n0. apply qeq_imp_qeqT.
      unfold dyd_axis. cbn [projT1 real_const].
      setoid_replace (projT1 (real_mult (real_const (Z.of_nat 0 # 1)) dyd_ln2) n0)
        with ((Z.of_nat 0 # 1) * projT1 dyd_ln2 n0)
        by (apply qeqT_imp_qeq; apply real_mult_proj).
      ring. }
    split.
    + apply (dyd_le_b_eq_r _ _ _
               (dyd_le_b_refl (real_const ((Z.of_nat 0 # 1) * lo2)%Q))
               (Hax0 lo2)).
    + split.
      * apply (dyd_le_b_eq_l _ _ _
                 (dyd_le_b_refl (real_const ((Z.of_nat 0 # 1) * hi2)%Q))
                 (Hax0 hi2)).
      * apply qeq_imp_qeqT. apply qeqT_imp_qeq in Hw.
        setoid_replace ((Z.of_nat 0 # 1) * hi2 - (Z.of_nat 0 # 1) * lo2)
          with (2 * ((Z.of_nat 0 # 1) * t2 n)) by ring.
        apply Qeq_refl.
  - exists ((Z.of_nat (Nat.succ j') # 1) * lo2)%Q.
    exists ((Z.of_nat (Nat.succ j') # 1) * hi2)%Q.
    assert (Hcj : real_lt real_zero (real_const (Z.of_nat (Nat.succ j') # 1)))
      by (apply real_const_pos; exact (dyd_const_pos_Q_S j')).
    split.
    + (* lower bound: evd scaling + eq_l normalization *)
      apply (dyd_le_b_eq_l _ _ _
               (evd_le_b_mult_pos_l (real_const lo2) dyd_ln2
                  (real_const (Z.of_nat (Nat.succ j') # 1)) Hlo Hcj)
               ((dyd_mult_const_eq (Z.of_nat (Nat.succ j') # 1) lo2))).
    + split.
      * (* upper bound: evd scaling + eq_r normalization *)
        apply (dyd_le_b_eq_r _ _ _
                 (evd_le_b_mult_pos_l dyd_ln2 (real_const hi2)
                    (real_const (Z.of_nat (Nat.succ j') # 1)) Hhi Hcj)
                 (dyd_mult_const_eq (Z.of_nat (Nat.succ j') # 1) hi2)).
      * (* width: QeqT bridge + ring reshape *)
        apply qeq_imp_qeqT. apply qeqT_imp_qeq in Hw.
        setoid_replace
          ((Z.of_nat (Nat.succ j') # 1) * hi2 - (Z.of_nat (Nat.succ j') # 1) * lo2)
          with ((Z.of_nat (Nat.succ j') # 1) * (hi2 - lo2)) by ring.
        setoid_rewrite Hw.
        setoid_replace ((Z.of_nat (Nat.succ j') # 1) * (2 * t2 n))
          with (2 * ((Z.of_nat (Nat.succ j') # 1) * t2 n)) by ring.
        apply Qeq_refl.
Defined.

(* Negative axis: the -(j+1)*[lo2,hi2] envelope (flip + mult_pos_l +       *)
(* mult_opp reshapes). *)
Theorem dyd_ln_env_neg : forall (j n : nat),
  sigT (fun lo : Q => sigT (fun hi : Q =>
    And (real_le_b (real_const lo) (dyd_axis_neg j))
        (And (real_le_b (dyd_axis_neg j) (real_const hi))
             (QeqT (hi - lo) (2 * ((Z.of_nat (Nat.succ j) # 1) * t2 n)))))).
Proof.
  intros j n.
  destruct (c3e_env_ln2 n) as [lo2 [hi2 [Hlo [Hhi Hw]]]].
  exists ((- ((Z.of_nat (Nat.succ j) # 1) * hi2))%Q).
  exists ((- ((Z.of_nat (Nat.succ j) # 1) * lo2))%Q).
  assert (Hck : real_lt real_zero (real_const (Z.of_nat (Nat.succ j) # 1)))
    by (apply real_const_pos; exact (dyd_const_pos_Q_S j)).
  assert (Hmultopp : real_eq (real_mult (real_const (Z.of_nat (Nat.succ j) # 1))
                                        (real_opp dyd_ln2))
                             (real_opp (real_mult (real_const (Z.of_nat (Nat.succ j) # 1))
                                                  dyd_ln2)))
    by (apply dyd_mult_opp_r).
  (* pointwise constant reshapes: const(-k*q) as opp(ck*const q) *)
  assert (Hclo : real_eq (real_const (- ((Z.of_nat (Nat.succ j) # 1) * lo2))%Q)
                         (real_opp (real_mult (real_const (Z.of_nat (Nat.succ j) # 1))
                                              (real_const lo2)))).
  { apply real_eq_of_zero_diff. intro n0. apply qeq_imp_qeqT.
    cbn [projT1 real_const real_opp real_mult]. ring. }
  assert (Hchi : real_eq (real_const (- ((Z.of_nat (Nat.succ j) # 1) * hi2))%Q)
                         (real_opp (real_mult (real_const (Z.of_nat (Nat.succ j) # 1))
                                              (real_const hi2)))).
  { apply real_eq_of_zero_diff. intro n0. apply qeq_imp_qeqT.
    cbn [projT1 real_const real_opp real_mult]. ring. }
  split.
  - (* lower bound: Hhi scaled, flipped, then double eq normalization *)
    apply (dyd_le_b_eq_r _ _ _
             (dyd_le_b_eq_l _ _ _
                (dyd_le_b_opp_flip _ _
                   (evd_le_b_mult_pos_l dyd_ln2 (real_const hi2)
                      (real_const (Z.of_nat (Nat.succ j) # 1)) Hhi Hck))
                Hchi)
             (real_eq_sym _ _ Hmultopp)).
  - split.
    + (* upper bound: Hlo scaled, flipped, then double eq normalization *)
      apply (dyd_le_b_eq_r _ _ _
               (dyd_le_b_eq_l _ _ _
                  (dyd_le_b_opp_flip _ _
                     (evd_le_b_mult_pos_l (real_const lo2) dyd_ln2
                        (real_const (Z.of_nat (Nat.succ j) # 1)) Hlo Hck))
                  (real_eq_sym _ _ Hmultopp))
               (real_eq_sym _ _ Hclo)).
    + (* width: (-k*lo2) - (-k*hi2) == k*(hi2-lo2) == 2*k*t2 n *)
      apply qeq_imp_qeqT. apply qeqT_imp_qeq in Hw.
      setoid_replace ((- ((Z.of_nat (Nat.succ j) # 1) * lo2))
                      - (- ((Z.of_nat (Nat.succ j) # 1) * hi2)))
        with ((Z.of_nat (Nat.succ j) # 1) * (hi2 - lo2)) by ring.
      setoid_rewrite Hw.
      setoid_replace ((Z.of_nat (Nat.succ j) # 1) * (2 * t2 n))
        with (2 * ((Z.of_nat (Nat.succ j) # 1) * t2 n)) by ring.
      apply Qeq_refl.
Defined.

(* ============================================================ *)
(* Section 2: rate piece: the axis width 2*j*t2 n converges       *)
(* constructively (c3e_env_rate engine, N about ceil(c/eps))      *)
(* ============================================================ *)

Theorem dyd_axis_rate : forall (j : nat) (eps : Q), QltT 0 eps ->
  sigT (fun N : nat => forall n : nat, NatLe N n ->
    QltT (2 * ((Z.of_nat j # 1) * t2 n)) eps).
Proof.
  intros j eps Heps. destruct j as [|j'].
  - (* degenerate j = 0: 2*0*t2 n == 0 < eps closes directly *)
    exists 0%nat. intros n Hn.
    apply (qltT_eq_compat_l 0%Q).
    + apply qeq_imp_qeqT.
      assert (Hz1 : (Z.of_nat 0 # 1) == 0%Q) by reflexivity.
      rewrite Hz1. ring.
    + exact Heps.
  - assert (Hrate : forall n : nat,
        Qle (2 * ((Z.of_nat (Nat.succ j') # 1) * t2 n))
            ((Z.of_nat (Nat.succ j') # 1) / (Z.of_nat (n + 1) # 1))).
    { intro n. unfold t2.
      setoid_replace (2 * ((Z.of_nat (Nat.succ j') # 1) * (1 / (Z.of_nat (2 * n + 2) # 1))))
        with (2 * (Z.of_nat (Nat.succ j') # 1) / (Z.of_nat (2 * n + 2) # 1)).
      * apply QleT'_to_Qle.
        apply (q_le_div_le (2 * (Z.of_nat (Nat.succ j') # 1))
                           (Z.of_nat (2 * n + 2) # 1)
                           (Z.of_nat (Nat.succ j') # 1) (Z.of_nat (n + 1) # 1)).
        -- apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden]. lia.
        -- apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden]. lia.
        -- apply qeq_le. apply qeq_imp_qeqT.
           unfold Qeq. cbn [Qnum Qden Qmult]. repeat rewrite Z.mul_1_r.
           replace (2 * n + 2)%nat with (2 * (n + 1))%nat by lia.
           rewrite Nat2Z.inj_mul. ring.
      * (* reshape chain: 2*(j*(1/X)) == (2*j)/X *)
        transitivity
          ((2 * (Z.of_nat (Nat.succ j') # 1)) * (1 / (Z.of_nat (2 * n + 2) # 1)))%Q.
        -- ring.
        -- apply (qeqT_imp_qeq _ _
                    (c3e_mul_inv_div (2 * (Z.of_nat (Nat.succ j') # 1))
                                     (Z.of_nat (2 * n + 2) # 1))). }
    destruct (c3e_env_rate (fun v => (Z.of_nat (Nat.succ j') # 1) * t2 v)
                (Z.of_nat (Nat.succ j') # 1)
                (QltT_to_Qlt _ _ (dyd_const_pos_Q_S j')) Hrate
                eps (QltT_to_Qlt _ _ Heps)) as [N HN].
    exists N. intros n Hn. exact (HN n (NatLe_drop _ _ Hn)).
Defined.

(* ============================================================ *)
(* Section 3: shift identity (general m): ln(m/2^k) = ln m -      *)
(* k*ln 2                                                        *)
(* ============================================================ *)

(* 3.1 constant positivity certificate (transparent body, feeding the     *)
(* premise positions of real_inv_pos / real_log). *)
Definition dyd_const_pos (m : Q) (Hm : QltT 0 m) :
  real_lt real_zero (real_const m).
Proof.
  exists ((m * (1#2))%Q). split.
  - apply Qlt_to_QltT.
    apply (Qmult_lt_0_compat m (1#2)%Q).
    + exact (QltT_to_Qlt _ _ Hm).
    + exact (QltT_to_Qlt _ _ dyd_half_Qpos).
  - exists 0%nat. intros n Hn.
    apply (qltT_eq_compat_l (m / 2)%Q).
    + apply dyd_qeqT_sym. exact (c3e_mul_inv_div m 2%Q).
    + apply (qltT_eq_compat_r (projT1 (real_const m) n - projT1 real_zero n)%Q m).
      * apply qeq_imp_qeqT.
        try setoid_replace (projT1 (real_const m) n) with m by reflexivity.
        try setoid_replace (projT1 real_zero n) with 0%Q by reflexivity.
        ring.
      * apply (q_half_lt m). exact Hm.
Defined.

(* 3.2 constant reciprocal projection (real_inv_pos at a constant: both    *)
(* branches give 1/m). *)
Lemma dyd_const_inv_proj : forall (m : Q) (Hm : QltT 0 m) (n : nat),
  QeqT (projT1 (real_inv_pos (real_const m) (dyd_const_pos m Hm)) n) (1 / m)%Q.
Proof.
  intros m Hm n. apply qeq_imp_qeqT.
  unfold real_inv_pos, dyd_const_pos, real_const. cbn.
  destruct (Nat.leb 0 n); cbn;
    unfold Qdiv; cbn; rewrite Qmult_1_l; reflexivity.
Defined.

(* 3.3 shift-envelope basis lemma: the two-sided envelope of LNM - k*ln2   *)
(* (flip + mult_pos_l + plus_compat). *)
Theorem dyd_shift_env : forall (LNM : Real) (a b : Q),
  real_le_b (real_const a) LNM -> real_le_b LNM (real_const b) ->
  forall (k n : nat),
  sigT (fun lo : Q => sigT (fun hi : Q =>
    And (real_le_b (real_const lo)
                    (real_plus LNM
                       (real_opp (real_mult (real_const (Z.of_nat k # 1)) dyd_ln2))))
        (And (real_le_b (real_plus LNM
                           (real_opp (real_mult (real_const (Z.of_nat k # 1)) dyd_ln2)))
                        (real_const hi))
             (QeqT (hi - lo) ((b - a) + 2 * ((Z.of_nat k # 1) * t2 n)))))).
Proof.
  intros LNM a b H H' k n.
  destruct (c3e_env_ln2 n) as [lo2 [hi2 [Hlo [Hhi Hw]]]].
  destruct k as [|k'].
  - (* degenerate k = 0: the anchor is LNM itself, envelope = the ln-m piece *)
    exists a. exists b.
    assert (Hax0 : real_eq (real_plus LNM
                    (real_opp (real_mult (real_const (Z.of_nat 0 # 1)) dyd_ln2)))
                   LNM).
    { apply real_eq_of_zero_diff. intro n0. apply qeq_imp_qeqT.
      setoid_replace
        (projT1 (real_plus LNM
                   (real_opp (real_mult (real_const (Z.of_nat 0 # 1)) dyd_ln2))) n0)
        with (projT1 LNM n0
                + projT1 (real_opp (real_mult (real_const (Z.of_nat 0 # 1)) dyd_ln2)) n0)
        by (apply qeqT_imp_qeq; apply real_plus_proj).
      setoid_replace
        (projT1 (real_opp (real_mult (real_const (Z.of_nat 0 # 1)) dyd_ln2)) n0)
        with (- projT1 (real_mult (real_const (Z.of_nat 0 # 1)) dyd_ln2) n0)
        by (apply qeqT_imp_qeq; apply real_opp_proj).
      setoid_replace
        (projT1 (real_mult (real_const (Z.of_nat 0 # 1)) dyd_ln2) n0)
        with (projT1 (real_const (Z.of_nat 0 # 1)) n0 * projT1 dyd_ln2 n0)
        by (apply qeqT_imp_qeq; apply real_mult_proj).
      try setoid_replace (projT1 (real_const (Z.of_nat 0 # 1)) n0)
        with (Z.of_nat 0 # 1)%Q by reflexivity.
      try setoid_replace (Z.of_nat 0 # 1)%Q with 0%Q by reflexivity.
      ring. }
    split.
    + apply (dyd_le_b_eq_r _ _ _ H (real_eq_sym _ _ Hax0)).
    + split.
      * apply (dyd_le_b_eq_l _ _ _ H' (real_eq_sym _ _ Hax0)).
      * apply qeq_imp_qeqT. apply qeqT_imp_qeq in Hw.
        setoid_replace ((b - a) + 2 * ((Z.of_nat 0 # 1) * t2 n))
          with (b - a) by ring.
        apply Qeq_refl.
  - exists ((a - (Z.of_nat (Nat.succ k') # 1) * hi2)%Q).
    exists ((b - (Z.of_nat (Nat.succ k') # 1) * lo2)%Q).
    assert (Hck : real_lt real_zero (real_const (Z.of_nat (Nat.succ k') # 1)))
      by (apply real_const_pos; exact (dyd_const_pos_Q_S k')).
    (* pointwise constant reshapes: const(a - k*q) as const a + opp(ck*const q) *)
    assert (Hfml : forall q : Q,
               real_eq (real_const (a - (Z.of_nat (Nat.succ k') # 1) * q)%Q)
                       (real_plus (real_const a)
                          (real_opp (real_mult (real_const (Z.of_nat (Nat.succ k') # 1))
                                               (real_const q))))).
    { intro q. apply real_eq_of_zero_diff. intro n0. apply qeq_imp_qeqT.
      cbn [projT1 real_const real_plus real_opp real_mult real_one]. ring. }
    assert (Hfmr : forall q : Q,
               real_eq (real_const (b - (Z.of_nat (Nat.succ k') # 1) * q)%Q)
                       (real_plus (real_const b)
                          (real_opp (real_mult (real_const (Z.of_nat (Nat.succ k') # 1))
                                               (real_const q))))).
    { intro q. apply real_eq_of_zero_diff. intro n0. apply qeq_imp_qeqT.
      cbn [projT1 real_const real_plus real_opp real_mult real_one]. ring. }
    split.
    + (* lower bound: plus_compat(H, flip(evd ... Hhi)) *)
      apply (dyd_le_b_eq_l _ _ _
               (dyd_le_b_plus_compat (real_const a) LNM
                  (real_opp (real_mult (real_const (Z.of_nat (Nat.succ k') # 1)) (real_const hi2)))
                  (real_opp (real_mult (real_const (Z.of_nat (Nat.succ k') # 1)) dyd_ln2))
                  H
                  (dyd_le_b_opp_flip _ _
                     (evd_le_b_mult_pos_l dyd_ln2 (real_const hi2)
                        (real_const (Z.of_nat (Nat.succ k') # 1)) Hhi Hck)))
               (real_eq_sym _ _ (Hfml hi2))).
    + split.
      * (* upper bound: plus_compat(H', flip(evd ... Hlo)) *)
        apply (dyd_le_b_eq_r _ _ _
                 (dyd_le_b_plus_compat LNM (real_const b)
                    (real_opp (real_mult (real_const (Z.of_nat (Nat.succ k') # 1)) dyd_ln2))
                    (real_opp (real_mult (real_const (Z.of_nat (Nat.succ k') # 1)) (real_const lo2)))
                    H'
                    (dyd_le_b_opp_flip _ _
                       (evd_le_b_mult_pos_l (real_const lo2) dyd_ln2
                          (real_const (Z.of_nat (Nat.succ k') # 1)) Hlo Hck)))
                 (real_eq_sym _ _ (Hfmr lo2))).
      * (* width: (b-k*lo2)-(a-k*hi2) == (b-a)+k*(hi2-lo2) == (b-a)+2*k*t2 n *)
        apply qeq_imp_qeqT. apply qeqT_imp_qeq in Hw.
        setoid_replace
          ((b - (Z.of_nat (Nat.succ k') # 1) * lo2) - (a - (Z.of_nat (Nat.succ k') # 1) * hi2))
          with ((b - a) + (Z.of_nat (Nat.succ k') # 1) * (hi2 - lo2)) by ring.
        setoid_rewrite Hw.
        setoid_replace ((b - a) + (Z.of_nat (Nat.succ k') # 1) * (2 * t2 n))
          with ((b - a) + 2 * ((Z.of_nat (Nat.succ k') # 1) * t2 n)) by ring.
        apply Qeq_refl.
Defined.

(* 3.4 main piece: the constructive ln envelope of the dyadic grid point    *)
(* x = m*2^(-k) (ln-m segment: the evd_log_ge_inv_one_B lower bound and     *)
(* the real_log_le_linear_B upper bound sandwich; width convention: the     *)
(* ln-m segment keeps its fixed width (b-a), the k*ln2 segment converges). *)
Theorem dyd_ln_env : forall (m : Q) (Hm : QltT 0 m) (k n : nat),
  sigT (fun lo : Q => sigT (fun hi : Q =>
    And (real_le_b (real_const lo)
                    (real_plus (real_log (real_const m) (dyd_const_pos m Hm))
                               (real_opp (real_mult (real_const (Z.of_nat k # 1))
                                                    dyd_ln2))))
        (And (real_le_b (real_plus (real_log (real_const m) (dyd_const_pos m Hm))
                                   (real_opp (real_mult (real_const (Z.of_nat k # 1))
                                                        dyd_ln2)))
                        (real_const hi))
             (QeqT (hi - lo) (((m - 1) - (1 - 1 / m))
                              + 2 * ((Z.of_nat k # 1) * t2 n)))))).
Proof.
  intros m Hm k n.
  (* ln-m lower branch: log m >= 1 - 1/m (B-form + constant-reciprocal       *)
  (* pointwise reshape). *)
  assert (Hleglo : real_le_b (real_const ((1 - 1 / m)%Q))
                             (real_log (real_const m) (dyd_const_pos m Hm))).
  { apply (dyd_le_b_eq_l _ _ _ (evd_log_ge_inv_one_B (real_const m)
                                  (dyd_const_pos m Hm))).
    apply real_eq_of_zero_diff. intro n0. apply qeq_imp_qeqT.
    setoid_replace (projT1 (real_const (1 - 1 / m)%Q) n0)
      with (1 - 1 / m)%Q by reflexivity.
    setoid_replace
      (projT1 (real_plus real_one
                 (real_opp (real_inv_pos (real_const m) (dyd_const_pos m Hm)))) n0)
      with (projT1 real_one n0
              + projT1 (real_opp (real_inv_pos (real_const m) (dyd_const_pos m Hm))) n0)
      by (apply qeqT_imp_qeq; apply real_plus_proj).
    setoid_replace
      (projT1 (real_opp (real_inv_pos (real_const m) (dyd_const_pos m Hm))) n0)
      with (- projT1 (real_inv_pos (real_const m) (dyd_const_pos m Hm)) n0)
      by (apply qeqT_imp_qeq; apply real_opp_proj).
    try setoid_replace (projT1 real_one n0) with 1%Q by reflexivity.
    setoid_replace
      (projT1 (real_inv_pos (real_const m) (dyd_const_pos m Hm)) n0)
      with (1 / m)%Q by (apply qeqT_imp_qeq; apply (dyd_const_inv_proj m Hm n0)).
    ring. }
  (* ln-m upper branch: log m <= m - 1 (real_log_le_linear_B + reshape). *)
  assert (Hleghi : real_le_b (real_log (real_const m) (dyd_const_pos m Hm))
                             (real_const ((m - 1)%Q))).
  { apply (dyd_le_b_eq_r _ _ _
             (real_log_le_linear_B (real_const m) (dyd_const_pos m Hm))).
    apply real_eq_of_zero_diff. intro n0. apply qeq_imp_qeqT.
    cbn [projT1 real_const real_plus real_opp real_mult real_one]. ring. }
  apply (dyd_shift_env (real_log (real_const m) (dyd_const_pos m Hm))
                       ((1 - 1 / m)%Q) ((m - 1)%Q) Hleglo Hleghi k n).
Defined.

(* ============================================================ *)
(* Section 4: family piece: the ln(2^j*(1+t)) envelope on the     *)
(* positive annulus                                              *)
(* ============================================================ *)

(* 4.1 positivity of 1+t (pointwise construction: the witness t/2). *)
Lemma dyd_one_plus_const_pos : forall t : Q, QltT 0 t ->
  real_lt real_zero (real_plus real_one (real_const t)).
Proof.
  intros t Ht. exists ((t * (1#2))%Q). split.
  - apply Qlt_to_QltT.
    setoid_replace (t * (1#2))%Q with (t / 2)%Q
      by field.
    apply (Qmult_lt_0_compat t (1#2)%Q).
    + exact (QltT_to_Qlt _ _ Ht).
    + exact (QltT_to_Qlt _ _ dyd_half_Qpos).
  - exists 0%nat. intros n Hn. apply Qlt_to_QltT.
    setoid_replace (projT1 (real_plus real_one (real_const t)) n) with (1 + t)%Q
      by (apply qeqT_imp_qeq; apply real_plus_proj).
    try setoid_replace (projT1 real_zero n) with 0%Q by reflexivity.
    setoid_replace (t * (1#2))%Q with (t / 2)%Q
      by field.
    try setoid_replace (1 + t - 0)%Q with (1 + t)%Q by ring.
    apply (Qlt_le_trans (t / 2)%Q t).
    + exact (QltT_to_Qlt _ _ (q_half_lt t Ht)).
    + assert (H01 : Qle 0 1) by (unfold Qle; simpl; lia).
      assert (Hstep : Qle (0 + t)%Q (1 + t)%Q)
        by (apply (Qplus_le_compat 0%Q 1%Q t t H01 (Qle_refl t))).
      setoid_replace (0 + t)%Q with t in Hstep by ring.
      exact Hstep.
Defined.

(* 4.2 annulus anchor. *)
Definition dyd_annulus (j : nat) (t : Q) (Ht : QltT 0 t) : Real :=
  real_plus (dyd_axis j)
            (real_log (real_plus real_one (real_const t))
                      (dyd_one_plus_const_pos t Ht)).

(* 4.3 main piece: the two-sided ln(2^j*(1+t)) envelope, width             *)
(* = 2*j*t2 n (axis segment, converging) + t*t (fixed width, recorded      *)
(* as such). *)
Theorem dyd_ln_env_family : forall (j : nat) (t : Q) (Ht : QltT 0 t) (n : nat),
  sigT (fun lo : Q => sigT (fun hi : Q =>
    And (real_le_b (real_const lo) (dyd_annulus j t Ht))
        (And (real_le_b (dyd_annulus j t Ht) (real_const hi))
             (QeqT (hi - lo) (2 * ((Z.of_nat j # 1) * t2 n) + t * t))))).
Proof.
  intros j t Ht n.
  destruct (dyd_ln_env_pos j n) as [lo2 [hi2 [Hlo [Hhi Hw]]]].
  pose (Hs := dyd_one_plus_const_pos t Ht).
  assert (Htp : real_lt real_zero (real_const t))
    by (apply real_const_pos; exact Ht).
  exists ((lo2 + (t - t * t))%Q).
  exists ((hi2 + t)%Q).
  split.
  - (* lower bound: plus_compat(axis lower, log(1+t) lower t-t^2) + eq_l     *)
    (* normalization *)
    unfold dyd_annulus.
    apply (dyd_le_b_eq_l _ _ _
             (dyd_le_b_plus_compat (real_const lo2) (dyd_axis j)
                (real_plus (real_const t)
                   (real_opp (real_mult (real_const t) (real_const t))))
                (real_log (real_plus real_one (real_const t)) Hs)
                Hlo
                (real_log_one_plus_ge_B (real_const t) Htp Hs))).
    + apply real_eq_of_zero_diff. intro n0. apply qeq_imp_qeqT.
      cbn [projT1 real_const real_plus real_opp real_mult real_one]. ring.
  - split.
    + (* upper bound: plus_compat(axis upper, log(1+t) upper t) + eq_r        *)
      (* normalization *)
      unfold dyd_annulus.
      apply (dyd_le_b_eq_r _ _ _
               (dyd_le_b_plus_compat (dyd_axis j) (real_const hi2)
                  (real_log (real_plus real_one (real_const t)) Hs)
                  (real_const t)
                  Hhi
                  (real_log_one_plus_le_B (real_const t) Hs))).
      * apply dyd_plus_const_eq.
    + (* width: (hi2+t)-(lo2+(t-t^2)) == (hi2-lo2)+t*t == 2*j*t2 n + t*t *)
      apply qeq_imp_qeqT. apply qeqT_imp_qeq in Hw.
      setoid_replace ((hi2 + t) - (lo2 + (t - t * t)))
        with ((hi2 - lo2) + (t - (t - t * t))) by ring.
      setoid_rewrite Hw.
      ring.
Defined.

(* ============================================================ *)
(* Section 5: numeric witness: ln(3/2) in [1/4, 1/2] (the j=0,    *)
(* t=1/2 instance)                                               *)
(* ============================================================ *)

Corollary dyd_ln32_witness : forall n : nat,
  sigT (fun lo : Q => sigT (fun hi : Q =>
    And (real_le_b (real_const lo) (dyd_annulus 0 (1#2)%Q dyd_half_Qpos))
        (And (real_le_b (dyd_annulus 0 (1#2)%Q dyd_half_Qpos) (real_const hi))
             (QeqT (hi - lo)
                   (2 * ((Z.of_nat 0 # 1) * t2 n) + (1#2)%Q * (1#2)%Q))))).
Proof. intro n. exact (dyd_ln_env_family 0 (1#2)%Q dyd_half_Qpos n). Defined.

(* ============================================================ *)
(* Section 6: assumption audit (Print Assumptions per theorem)    *)
(* ============================================================ *)

Print Assumptions dyd_le_b_plus_compat.
Print Assumptions dyd_ln_env_pos.
Print Assumptions dyd_ln_env_neg.
Print Assumptions dyd_axis_rate.
Print Assumptions dyd_ln_env.
Print Assumptions dyd_ln_env_family.
Print Assumptions dyd_ln32_witness.
