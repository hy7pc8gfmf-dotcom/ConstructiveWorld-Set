(* ========================================================================= *)
(* Mission. The symplectic rotation family on decidable Set statement faces: *)
(* a rotation (c,s) is admissible iff c^2+s^2 = 1 (srs_rot_characterization, *)
(* with srs_rot_safe); iterated rotations obey the exact rate law            *)
(* ||rot^n p||^2 = (c^2+s^2)^n * ||p||^2 (srs_rot_pow, srs_qnpow,            *)
(* srs_rot_amp, srs_qnpow_one, srs_power_exact, srs_power_exact_gen,         *)
(* srs_power_rate, srs_power_contract, srs_pow_closed); Newton               *)
(* renormalization plugs into the amplification factor D := c^2+s^2          *)
(* (srs_renorm_rate, srs_deficit_eq); the syb block records the              *)
(* characteristic-polynomial, discriminant and qgap-defect bridge laws.      *)
(* Dependencies. S01_BaseRing (Set And); S12_B5RecycleSF (QId, qid_intro,   *)
(* qid_elim); S13_NLiveAudit (rot, norms2, symp2, PairId,                    *)
(* rot_preserves_norm, rot_compose, rot_preserves_symp); UpReqSpec2x2       *)
(* (sp2_qsq_nonneg, sp2_qle_lit1, sp2_qle_eq_l/r, sp2_qle_plus_r,           *)
(* sp2_qminus_0_r, sp2_qdisc, sp2_qnewton(_bnd), sp2_q4pow, sp2_qgap,       *)
(* sp2_sqrt_rate_core); S02_CauchyComplete (QeqT, qeq_imp_qeqT,             *)
(* qeqT_imp_qeq, QleT', Qle_to_QleT', QleT'_to_Qle, QltT, QltT_to_Qlt);     *)
(* Stdlib QArith/Arith.                                                     *)
(* References. ConstructiveWorld-Main/ConstructiveWorld_Live/               *)
(* UpReqSymplecticBridge.v (same proposition names, statement faces          *)
(* recarried on Set); form template NsepBudgetVerify.v in                   *)
(* ConstructiveWorld-Set/ConstructiveWorld_Live.                            *)
(* Constructivity. Zero Prop-headed statements: equality faces QId or QeqT, *)
(* order faces QleT' or QltT, conjunctions the Set And; the negated premise *)
(* of the deficit identity is recarried as decidable QltT 0 (x*x). Prop    *)
(* reasoning (stdlib Q-order lemmas, ring/field) stays inside proof bodies, *)
(* routed back at each exit; definitions transparent, Qed only on proofs.   *)
(* Zero axioms: the tail prints Print Assumptions per lemma and theorem.    *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" UpReqSymplecticBridge.v *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith Arith.Arith.
Require Import S01_BaseRing.
Require Import S12_B5RecycleSF.
Require Import S13_NLiveAudit.
Require Import UpReqSpec2x2.
Require Import S02_CauchyComplete.

Open Scope Q_scope.

Section SymplecticRotationSpec.

(* ===== A. Admissibility of a rotation: the characterization ===== *)

(* A rotation (c,s) is admissible when it preserves the squared norm of
   every point and the symplectic form omega of every pair of points.
   Both faces are carried by the decidable numeric equality QId. *)
Definition srs_rot_safe (c s : Q) : Set :=
  And (forall p : (Q * Q)%type, QId (norms2 (rot c s p)) (norms2 p))
      (forall p q : (Q * Q)%type,
         QId (symp2 (rot c s p) (rot c s q)) (symp2 p q)).

(* Characterization: c^2 + s^2 = 1 iff the rotation is admissible.
   Forward direction assembles the library preservation theorems;
   the reverse direction evaluates the symplectic form on the unit pair
   ((1,0),(0,1)), where preservation forces omega = c^2 + s^2 = 1. *)
Theorem srs_rot_characterization :
  forall c s : Q,
    And (QId (c * c + s * s) 1 -> srs_rot_safe c s)
        (srs_rot_safe c s -> QId (c * c + s * s) 1).
Proof.
  intros c s. split.
  - intro Hcs. split.
    + intro p. exact (rot_preserves_norm c s p Hcs).
    + intros p q. exact (rot_preserves_symp c s p q Hcs).
  - intros Hsafe. destruct Hsafe as [Hn Hs].
    pose proof (Hs (1%Q, 0%Q) (0%Q, 1%Q)) as Hu.
    assert (Hx : symp2 (rot c s (1%Q, 0%Q)) (rot c s (0%Q, 1%Q))
                 == (c * c + s * s)).
    { unfold symp2, rot. simpl. ring. }
    assert (Hy : symp2 (1%Q, 0%Q) (0%Q, 1%Q) == 1).
    { unfold symp2. simpl. ring. }
    apply qid_intro.
    pose proof (qeqT_imp_qeq _ _ (qid_elim _ _ Hu)) as He.
    rewrite Hx in He. rewrite Hy in He.
    exact He.
Qed.

(* ===== B. Powers and the exact rate law ===== *)

(* Iterated rotation. *)
Fixpoint srs_rot_pow (n : nat) (c s : Q) (p : (Q * Q)%type) : (Q * Q)%type :=
  match n with
  | O => p
  | Datatypes.S k => rot c s (srs_rot_pow k c s p)
  end.

(* Rational n-th power (multiplicative recursion). *)
Fixpoint srs_qnpow (n : nat) (q : Q) : Q :=
  match n with
  | O => 1%Q
  | Datatypes.S k => q * srs_qnpow k q
  end.

(* One-step amplification identity (no premise):
   ||rot(c,s) p||^2 = (c^2 + s^2) * ||p||^2. *)
Lemma srs_rot_amp : forall (c s : Q) (p : (Q * Q)%type),
  QId (norms2 (rot c s p)) ((c * c + s * s) * norms2 p).
Proof.
  intros c s p. apply qid_intro. unfold norms2, rot. simpl. ring.
Qed.

Lemma srs_qnpow_one : forall n : nat, QId (srs_qnpow n 1) 1.
Proof.
  induction n as [| k IH].
  - apply qid_intro. reflexivity.
  - cbn [srs_qnpow]. apply qid_intro. rewrite Qmult_1_l.
    exact (qeqT_imp_qeq _ _ (qid_elim _ _ IH)).
Qed.

(* Exact rate law: ||rot^n p||^2 = (c^2+s^2)^n * ||p||^2.  Each step
   multiplies the squared norm by exactly q := c^2+s^2. *)
Theorem srs_power_exact :
  forall (n : nat) (c s : Q) (p : (Q * Q)%type),
    QId (norms2 (srs_rot_pow n c s p))
        (srs_qnpow n (c * c + s * s) * norms2 p).
Proof.
  intros n. induction n as [| k IH]; intros c s p.
  - cbn [srs_rot_pow srs_qnpow]. apply qid_intro. ring.
  - cbn [srs_rot_pow srs_qnpow].
    assert (Hamp : QId (norms2 (rot c s (srs_rot_pow k c s p)))
                   ((c * c + s * s) * norms2 (srs_rot_pow k c s p)))
      by exact (srs_rot_amp c s (srs_rot_pow k c s p)).
    assert (Hi : norms2 (srs_rot_pow k c s p)
                 == srs_qnpow k (c * c + s * s) * norms2 p)
      by exact (qeqT_imp_qeq _ _ (qid_elim _ _ (IH c s p))).
    apply qid_intro.
    rewrite (qeqT_imp_qeq _ _ (qid_elim _ _ Hamp)), Hi. ring.
Qed.

(* Generalized base: the amplification factor may be any q with
   c^2+s^2 = q. *)
Lemma srs_power_exact_gen :
  forall (n : nat) (c s q : Q) (p : (Q * Q)%type),
    QId (c * c + s * s) q ->
    QId (norms2 (srs_rot_pow n c s p)) (srs_qnpow n q * norms2 p).
Proof.
  intros n. induction n as [| k IH]; intros c s q p Hq.
  - cbn [srs_rot_pow srs_qnpow]. apply qid_intro. ring.
  - cbn [srs_rot_pow srs_qnpow].
    assert (Hamp : QId (norms2 (rot c s (srs_rot_pow k c s p)))
                   ((c * c + s * s) * norms2 (srs_rot_pow k c s p)))
      by exact (srs_rot_amp c s (srs_rot_pow k c s p)).
    assert (Hi : norms2 (srs_rot_pow k c s p) == srs_qnpow k q * norms2 p)
      by exact (qeqT_imp_qeq _ _ (qid_elim _ _ (IH c s q p Hq))).
    apply qid_intro.
    rewrite (qeqT_imp_qeq _ _ (qid_elim _ _ Hamp)),
            (qeqT_imp_qeq _ _ (qid_elim _ _ Hq)), Hi. ring.
Qed.

(* Rate law: c^2+s^2 = 1 gives ||rot^n p||^2 = ||p||^2. *)
Theorem srs_power_rate :
  forall (n : nat) (c s : Q) (p : (Q * Q)%type),
    QId (c * c + s * s) 1 ->
    QId (norms2 (srs_rot_pow n c s p)) (norms2 p).
Proof.
  intros n c s p Hq.
  pose proof (srs_power_exact_gen n c s 1 p Hq) as Hg.
  apply qid_intro.
  assert (Hm : srs_qnpow n 1 * norms2 p == norms2 p).
  { rewrite (qeqT_imp_qeq _ _ (qid_elim _ _ (srs_qnpow_one n))).
    apply Qmult_1_l. }
  exact (Qeq_trans _ _ _ (qeqT_imp_qeq _ _ (qid_elim _ _ Hg)) Hm).
Qed.

(* Squares are nonnegative (decidable Set face). *)
Lemma srs_qsq_nonneg : forall q : Q, QleT' 0 (q * q).
Proof. intro q. apply Qle_to_QleT'. apply sp2_qsq_nonneg. Qed.

(* Squared norms are nonnegative. *)
Lemma srs_norms2_nonneg : forall p : (Q * Q)%type, QleT' 0 (norms2 p).
Proof.
  intro p. apply Qle_to_QleT'.
  destruct p as [x y]. unfold norms2. simpl.
  assert (Hxy : Qle (0 + 0) (x * x + y * y)).
  { apply Qplus_le_compat; apply sp2_qsq_nonneg. }
  rewrite Qplus_0_l in Hxy. exact Hxy.
Qed.

(* Nonnegativity of q^n. *)
Lemma srs_qnpow_nn : forall (n : nat) (q : Q),
  QleT' 0 q -> QleT' 0 (srs_qnpow n q).
Proof.
  intros n. induction n as [| k IH]; intros q H0.
  - cbn [srs_qnpow]. exact (Qle_to_QleT' _ _ sp2_qle_lit1).
  - cbn [srs_qnpow]. apply Qle_to_QleT'.
    exact (Qmult_le_0_compat q (srs_qnpow k q)
             (QleT'_to_Qle _ _ H0) (QleT'_to_Qle _ _ (IH q H0))).
Qed.

(* Contraction half: 0 <= q <= 1 gives q^n <= 1. *)
Lemma srs_qnpow_bnd : forall (n : nat) (q : Q),
  QleT' 0 q -> QleT' q 1 -> QleT' (srs_qnpow n q) 1.
Proof.
  induction n as [| k IH]; intros q H0 H1.
  - cbn [srs_qnpow]. apply qeq_imp_qle. reflexivity.
  - cbn [srs_qnpow]. apply Qle_to_QleT'.
    assert (Hstep : Qle (q * srs_qnpow k q) (1 * srs_qnpow k q))
      by exact (Qmult_le_compat_r q 1 (srs_qnpow k q)
                  (QleT'_to_Qle _ _ H1)
                  (QleT'_to_Qle _ _ (srs_qnpow_nn k q H0))).
    rewrite Qmult_1_l in Hstep.
    exact (Qle_trans _ _ _ Hstep
             (QleT'_to_Qle _ _ (IH q H0 H1))).
Qed.

(* Contraction law: q := c^2+s^2 with 0 <= q <= 1 gives the squared norm
   of the n-th iterate is at most ||p||^2. *)
Theorem srs_power_contract :
  forall (n : nat) (c s : Q) (p : (Q * Q)%type),
    QleT' (c * c + s * s) 1 -> QleT' 0 (c * c + s * s) ->
    QleT' (norms2 (srs_rot_pow n c s p)) (norms2 p).
Proof.
  intros n c s p H1 H0.
  assert (Hq1 : Qle (c * c + s * s) 1) by (apply QleT'_to_Qle; exact H1).
  assert (Hq0 : Qle 0 (c * c + s * s)) by (apply QleT'_to_Qle; exact H0).
  apply Qle_to_QleT'.
  assert (Hid : norms2 (srs_rot_pow n c s p)
                == srs_qnpow n (c * c + s * s) * norms2 p)
    by exact (qeqT_imp_qeq _ _ (qid_elim _ _ (srs_power_exact n c s p))).
  assert (Hb : Qle (srs_qnpow n (c * c + s * s) * norms2 p) (1 * norms2 p)).
  { apply Qmult_le_compat_r.
    - exact (QleT'_to_Qle _ _ (srs_qnpow_bnd n (c * c + s * s) H0 H1)).
    - exact (QleT'_to_Qle _ _ (srs_norms2_nonneg p)). }
  rewrite Qmult_1_l in Hb. rewrite Hid.
  exact Hb.
Qed.

(* ===== C. Support: closed form of rot^n and composition transfer ===== *)

(* Point equality: symmetry / transitivity / congruence under rot. *)
Lemma srs_pair_sym : forall a b : (Q * Q)%type, PairId a b -> PairId b a.
Proof.
  intros a b [Hx Hy]. split; apply qid_intro.
  - exact (Qeq_sym _ _ (qeqT_imp_qeq _ _ (qid_elim _ _ Hx))).
  - exact (Qeq_sym _ _ (qeqT_imp_qeq _ _ (qid_elim _ _ Hy))).
Qed.

Lemma srs_pair_trans :
  forall a b c0 : (Q * Q)%type, PairId a b -> PairId b c0 -> PairId a c0.
Proof.
  intros a b c0 [H1 H2] [H3 H4]. split; apply qid_intro.
  - exact (Qeq_trans _ _ _ (qeqT_imp_qeq _ _ (qid_elim _ _ H1))
             (qeqT_imp_qeq _ _ (qid_elim _ _ H3))).
  - exact (Qeq_trans _ _ _ (qeqT_imp_qeq _ _ (qid_elim _ _ H2))
             (qeqT_imp_qeq _ _ (qid_elim _ _ H4))).
Qed.

Lemma srs_pair_rot_cong : forall (c s : Q) (a b : (Q * Q)%type),
  PairId a b -> PairId (rot c s a) (rot c s b).
Proof.
  intros c s a b [Hx Hy]. unfold PairId, rot. simpl.
  split; apply qid_intro.
  - rewrite (qeqT_imp_qeq _ _ (qid_elim _ _ Hx)),
            (qeqT_imp_qeq _ _ (qid_elim _ _ Hy)). ring.
  - rewrite (qeqT_imp_qeq _ _ (qid_elim _ _ Hx)),
            (qeqT_imp_qeq _ _ (qid_elim _ _ Hy)). ring.
Qed.

(* Cosine/sine parameters of the n-th iterate (double-angle recursion):
   cos_n = c * cos_(n-1) - s * sin_(n-1),
   sin_n = s * cos_(n-1) + c * sin_(n-1). *)
Fixpoint srs_cos_pow (c s : Q) (n : nat) : Q :=
  match n with
  | O => 1%Q
  | Datatypes.S k => c * srs_cos_pow c s k - s * srs_sin_pow c s k
  end
with srs_sin_pow (c s : Q) (n : nat) : Q :=
  match n with
  | O => 0%Q
  | Datatypes.S k => s * srs_cos_pow c s k + c * srs_sin_pow c s k
  end.

(* Closed form: rot^n p = rot(cos_n, sin_n) p. *)
Theorem srs_pow_closed : forall (n : nat) (c s : Q) (p : (Q * Q)%type),
  PairId (srs_rot_pow n c s p)
         (rot (srs_cos_pow c s n) (srs_sin_pow c s n) p).
Proof.
  induction n as [| k IH]; intros c s p.
  - cbn [srs_rot_pow srs_cos_pow srs_sin_pow].
    unfold PairId, rot. simpl. split; apply qid_intro; ring.
  - cbn [srs_rot_pow srs_cos_pow srs_sin_pow].
    apply (srs_pair_trans _ _ _ (srs_pair_rot_cong c s _ _ (IH c s p))).
    apply srs_pair_sym.
    exact (rot_compose (srs_cos_pow c s k) (srs_sin_pow c s k) c s p).
Qed.

(* Norm transfer across one extra step: the amplification factor of the
   composite is still the single-step q = c^2+s^2. *)
Theorem srs_pow_norm_transfer :
  forall (n : nat) (c s : Q) (p : (Q * Q)%type),
    QId (norms2 (srs_rot_pow n c s (rot c s p)))
        ((c * c + s * s) * norms2 (srs_rot_pow n c s p)).
Proof.
  intros n c s p.
  assert (H1 : QId (norms2 (srs_rot_pow n c s (rot c s p)))
               (srs_qnpow n (c * c + s * s) * norms2 (rot c s p)))
    by exact (srs_power_exact n c s (rot c s p)).
  assert (H2 : QId (norms2 (rot c s p)) ((c * c + s * s) * norms2 p))
    by exact (srs_rot_amp c s p).
  assert (H3 : QId (norms2 (srs_rot_pow n c s p))
               (srs_qnpow n (c * c + s * s) * norms2 p))
    by exact (srs_power_exact n c s p).
  apply qid_intro.
  rewrite (qeqT_imp_qeq _ _ (qid_elim _ _ H1)),
          (qeqT_imp_qeq _ _ (qid_elim _ _ H2)),
          (qeqT_imp_qeq _ _ (qid_elim _ _ H3)). ring.
Qed.

(* ===== D. Newton renormalization plugged into the amplification factor ===== *)

(* The normalized rotation (c/x_n, s/x_n) with x_n the Newton iteration for
   sqrt(D), D := c^2+s^2, does not amplify norms (D <= x_n^2), and the
   residual gap_n * 4^n stays at most 3: exponential convergence rate. *)
Theorem srs_renorm_rate : forall c s : Q,
  QleT 1 (c * c + s * s) -> QleT' (c * c + s * s) 4 -> forall n : nat,
  And (QleT' (c * c + s * s)
              (sp2_qnewton (c * c + s * s) 2 n
               * sp2_qnewton (c * c + s * s) 2 n))
      (QleT' (sp2_qgap (c * c + s * s) (sp2_qnewton (c * c + s * s) 2 n)
              * sp2_q4pow n) 3%Q).
Proof.
  intros c s H1 H4 n.
  assert (Hq1 : Qle 1 (c * c + s * s)).
  { destruct H1 as [Hl | Hr].
    - apply Qlt_le_weak. apply QltT_to_Qlt. exact Hl.
    - destruct Hr. apply Qle_refl. }
  assert (Hq4 : Qle (c * c + s * s) 4) by (apply QleT'_to_Qle; exact H4).
  destruct (sp2_qnewton_bnd (c * c + s * s) Hq1 Hq4 n) as [_ [_ HDle]].
  split.
  - exact HDle.
  - apply Qle_to_QleT'.
    exact (sp2_sqrt_rate_core (c * c + s * s) Hq1 Hq4 n).
Qed.

(* Deficit identity: with x^2 > 0,
   1 - D / x^2 = (x^2 - D) / x^2, i.e. the loss 1 - D/x^2 is exactly the
   relative gap.  The nonzero premise is carried as the decidable QltT
   face 0 < x^2. *)
Lemma srs_deficit_eq : forall D x : Q,
  QltT 0 (x * x) ->
  QeqT (1 - D / (x * x)) ((x * x - D) / (x * x)).
Proof.
  intros D x H.
  assert (Hlt : (0 < x * x)%Q) by exact (QltT_to_Qlt _ _ H).
  assert (Hnex : ~ (x == 0)%Q).
  { intro Hz. rewrite Hz in Hlt. simpl in Hlt.
    exact (Qlt_irrefl 0%Q Hlt). }
  apply qeq_imp_qeqT. field. exact Hnex.
Qed.

End SymplecticRotationSpec.

Section SymplecticRotationBridge.

(* ===== Internal supports ===== *)

(* Cancellation of a vanishing square, on the QId face. *)
Lemma syb_qsq0_inv : forall q : Q, QId (q * q) 0 -> QId q 0.
Proof.
  intros q H.
  assert (Hq : (q * q)%Q == 0)
    by exact (qeqT_imp_qeq _ _ (qid_elim _ _ H)).
  assert (Hq0 : q == 0).
  { apply Qmult_integral in Hq. destruct Hq as [Hc | Hc]; exact Hc. }
  apply qid_intro. exact Hq0.
Qed.

(* Geometric sum: sum_{k<n} q^k, stepwise (prefix sum plus q^k). *)
Fixpoint syb_geomsum (n : nat) (q : Q) : Q :=
  match n with
  | O => 0%Q
  | Datatypes.S k => syb_geomsum k q + srs_qnpow k q
  end.

(* Geometric sum identity: 1 - q^n = (1 - q) * sum_{k<n} q^k. *)
Theorem syb_geomsum_pow : forall (n : nat) (q : Q),
  QId (1 - srs_qnpow n q) ((1 - q) * syb_geomsum n q).
Proof.
  intros n. induction n as [| k IH]; intro q.
  - apply qid_intro. cbn [srs_qnpow syb_geomsum]. ring.
  - apply qid_intro.
    cbn [srs_qnpow syb_geomsum].
    assert (Hi : 1 - srs_qnpow k q == (1 - q) * syb_geomsum k q)
      by exact (qeqT_imp_qeq _ _ (qid_elim _ _ (IH q))).
    assert (Hexp : (1 - q) * (syb_geomsum k q + srs_qnpow k q)
                   == (1 - q) * syb_geomsum k q + (1 - q) * srs_qnpow k q)
      by ring.
    rewrite Hexp, <- Hi. ring.
Qed.

(* q >= 0 gives q^n >= 0. *)
Lemma syb_qnpow_nn : forall (n : nat) (q : Q),
  QleT' 0 q -> QleT' 0 (srs_qnpow n q).
Proof.
  intros n. induction n as [| k IH]; intros q H0.
  - cbn [srs_qnpow]. exact (Qle_to_QleT' _ _ sp2_qle_lit1).
  - cbn [srs_qnpow]. apply Qle_to_QleT'.
    exact (Qmult_le_0_compat q (srs_qnpow k q)
             (QleT'_to_Qle _ _ H0) (QleT'_to_Qle _ _ (IH q H0))).
Qed.

(* q >= 0 gives sum_{k<n} q^k >= 0. *)
Lemma syb_geomsum_nn : forall (n : nat) (q : Q),
  QleT' 0 q -> QleT' 0 (syb_geomsum n q).
Proof.
  intros n. induction n as [| k IH]; intros q H0.
  - cbn [syb_geomsum]. exact (Qle_to_QleT' _ _ (Qle_refl 0%Q)).
  - cbn [syb_geomsum]. apply Qle_to_QleT'.
    assert (Hs : Qle (0 + 0) (syb_geomsum k q + srs_qnpow k q)).
    { apply Qplus_le_compat;
        [exact (QleT'_to_Qle _ _ (IH q H0))
         | exact (QleT'_to_Qle _ _ (syb_qnpow_nn k q H0))]. }
    assert (Hz : (0 == 0 + 0)%Q) by ring.
    exact (sp2_qle_eq_l (0 + 0)%Q 0%Q
             (syb_geomsum k q + srs_qnpow k q)%Q Hz Hs).
Qed.

(* ===== Slot 1: characteristic polynomial identity and Q-root degeneracy ===== *)

(* Characteristic polynomial of rot(c,s) = [[c,-s],[s,c]] evaluated at t:
   (t-c)^2 + s^2 = t^2 - 2*c*t + (c^2+s^2) (trace 2c, determinant c^2+s^2). *)
Theorem syb_charpoly : forall c s t : Q,
  QId ((t - c) * (t - c) + s * s)
      (t * t - 2 * (c * t) + (c * c + s * s)).
Proof.
  intros c s t. apply qid_intro. ring.
Qed.

(* Unit case (c^2+s^2 = 1): charpoly = t^2 - 2*c*t + 1. *)
Theorem syb_charpoly_unit : forall c s t : Q,
  QId (c * c + s * s) 1 ->
  QId ((t - c) * (t - c) + s * s) (t * t - 2 * (c * t) + 1).
Proof.
  intros c s t H.
  pose proof (qeqT_imp_qeq _ _ (qid_elim _ _ (syb_charpoly c s t))) as H1.
  apply qid_intro. rewrite H1, (qeqT_imp_qeq _ _ (qid_elim _ _ H)).
  apply Qeq_refl.
Qed.

(* A Q-root of the characteristic polynomial forces degeneracy:
   (t-c)^2 + s^2 = 0 gives t = c and s = 0.  The argument is purely
   constructive: both squares are nonnegative and their vanishing sum
   pins each of them to zero (antisymmetry of the order). *)
Theorem syb_root_forces_degenerate : forall c s t : Q,
  QId ((t - c) * (t - c) + s * s) 0 ->
  And (QId t c) (QId s 0).
Proof.
  intros c s t H.
  assert (Hq : (t - c) * (t - c) + s * s == 0)
    by exact (qeqT_imp_qeq _ _ (qid_elim _ _ H)).
  assert (Ha : Qle 0 ((t - c) * (t - c))) by apply sp2_qsq_nonneg.
  assert (Hb : Qle 0 (s * s)) by apply sp2_qsq_nonneg.
  assert (Hale : Qle ((t - c) * (t - c)) ((t - c) * (t - c) + s * s))
    by exact (sp2_qle_plus_r _ _ Hb).
  assert (Ha0 : (t - c) * (t - c) == 0).
  { apply Qle_antisym.
    - exact (Qle_trans _ _ _ Hale (sp2_qeq_le _ _ Hq)).
    - exact Ha. }
  assert (Hble : Qle (s * s) (s * s + (t - c) * (t - c)))
    by exact (sp2_qle_plus_r _ _ Ha).
  assert (Hcomm : (s * s + (t - c) * (t - c))%Q
                  == ((t - c) * (t - c) + s * s)%Q) by ring.
  assert (Hb0 : s * s == 0).
  { apply Qle_antisym.
    - exact (Qle_trans _ _ _ Hble
               (sp2_qle_eq_l _ _ _ Hcomm (sp2_qeq_le _ _ Hq))).
    - exact Hb. }
  assert (Htc : t - c == 0).
  { apply Qmult_integral in Ha0.
    destruct Ha0 as [Hm1 | Hm2]; [exact Hm1 | exact Hm2]. }
  split.
  - apply qid_intro.
    assert (Ht : t == c + (t - c)) by ring.
    rewrite Htc, Qplus_0_r in Ht. exact Ht.
  - exact (syb_qsq0_inv s (qid_intro _ _ Hb0)).
Qed.

(* ===== Slot 2: preservation restated on the bridge statement faces ===== *)

(* Isometry half of the characterization, as a standalone statement. *)
Theorem syb_symplectic_isometry : forall c s : Q,
  QId (c * c + s * s) 1 ->
  And (forall p : (Q * Q)%type, QId (norms2 (rot c s p)) (norms2 p))
      (forall p q : (Q * Q)%type,
         QId (symp2 (rot c s p) (rot c s q)) (symp2 p q)).
Proof.
  intros c s H.
  destruct (srs_rot_characterization c s) as [Hfwd _].
  exact (Hfwd H).
Qed.

(* General 2x2 characteristic discriminant:
   (a+d)^2 - 4*(a*d - b*b') = (a-d)^2 + 4*b*b'.  For a symmetric matrix
   (b = b') this reduces to (a-d)^2 + 4*b^2, the symmetric-slot form. *)
Theorem syb_chardisc_gen : forall a d b b' : Q,
  QId ((a + d) * (a + d) - 4 * (a * d - b * b'))
      ((a - d) * (a - d) + 4 * b * b').
Proof.
  intros a d b b'. apply qid_intro. ring.
Qed.

(* True characteristic discriminant of the rotation (a=d=c, b=-s, b'=s):
   (c-c)^2 + 4*(-s)*s = -4*s^2, the concrete negative-discriminant face. *)
Theorem syb_chardisc_rot : forall c s : Q,
  QId ((c - c) * (c - c) + 4 * (- s) * s) (-4 * (s * s)).
Proof.
  intros c s. apply qid_intro. ring.
Qed.

(* Symmetric slot value at the rotation position (c,c,-s): 4*s^2 >= 0. *)
Theorem syb_qdisc_slot_rot : forall c s : Q,
  QId (sp2_qdisc c c (- s)) (4 * (s * s)).
Proof.
  intros c s. apply qid_intro. unfold sp2_qdisc. ring.
Qed.

(* Slot-agreement obstruction: if the symmetric slot value coincides with
   the true characteristic discriminant, then s = 0.  The symmetric slot
   sees the rotation discriminant exactly at degenerate rotations; the
   negative branch (s <> 0) is structurally shadowed. *)
Theorem syb_slot_agree : forall c s : Q,
  QId (sp2_qdisc c c (- s)) ((c - c) * (c - c) + 4 * (- s) * s) ->
  QId s 0.
Proof.
  intros c s H.
  assert (Hq : sp2_qdisc c c (- s) == (c - c) * (c - c) + 4 * (- s) * s)
    by exact (qeqT_imp_qeq _ _ (qid_elim _ _ H)).
  assert (Hz : (sp2_qdisc c c (- s)
                - ((c - c) * (c - c) + 4 * (- s) * s))%Q == 0).
  { rewrite Hq. ring. }
  unfold sp2_qdisc in Hz.
  (* The slot difference is exactly 8*s^2; a vanishing difference gives
     8*s^2 = 0, hence s^2 = 0, hence s = 0. *)
  assert (H8 : (8 * (s * s))%Q == 0).
  { apply (Qeq_trans (8 * (s * s))%Q
             (((c - c) * (c - c) + 4 * - s * - s)
              - ((c - c) * (c - c) + 4 * - s * s))%Q 0%Q).
    - ring.
    - exact Hz. }
  assert (Hm : ((1#8) * (8 * (s * s)))%Q == 0).
  { rewrite H8. apply Qmult_0_r. }
  assert (Has : ((1#8) * (8 * (s * s)))%Q == (((1#8) * 8) * (s * s))%Q)
    by ring.
  rewrite Has in Hm.
  assert (Hunit : (((1#8) * 8)%Q) == 1) by reflexivity.
  rewrite Hunit, Qmult_1_l in Hm.
  exact (syb_qsq0_inv s (qid_intro _ _ Hm)).
Qed.

(* Negativity assumption forces degeneracy: if the true characteristic
   discriminant (c-c)^2 + 4*(-s)*s is assumed nonnegative, then s = 0 by
   the two-sided pin 0 <= 4*s^2 and -4*s^2 <= 0 on the ordered field Q.
   This is the constructive path that substitutes for a classical
   real-order branch on the rotation carrier. *)
Theorem syb_negdisc_degenerate : forall c s : Q,
  QleT' 0 ((c - c) * (c - c) + 4 * (- s) * s) ->
  QId s 0.
Proof.
  intros c s H.
  assert (Hq : Qle 0 ((c - c) * (c - c) + 4 * (- s) * s))
    by (apply QleT'_to_Qle; exact H).
  assert (H0 : (4 * (- s) * s == (c - c) * (c - c) + 4 * (- s) * s)%Q)
    by ring.
  assert (Hg : Qle 0 (4 * (- s) * s)) by exact (sp2_qle_eq_r _ _ _ H0 Hq).
  assert (Hpos : Qle 0 (4 * (s * s))).
  { assert (Hid : (4 * (s * s) == (2 * s) * (2 * s))%Q) by ring.
    exact (sp2_qle_eq_r 0%Q ((2 * s) * (2 * s))%Q (4 * (s * s))%Q Hid
             (sp2_qsq_nonneg (2 * s)%Q)). }
  assert (Hid2 : (4 * (- s) * s == - (4 * (s * s)))%Q) by ring.
  assert (Ho : Qle (- (4 * (s * s))) (- 0))
    by exact (Qopp_le_compat _ _ Hpos).
  assert (Hflip0 : Qle (4 * (- s) * s) (- 0))
    by exact (sp2_qle_eq_l (-(4 * (s * s)))%Q (4 * (- s) * s)%Q
               (- 0)%Q Hid2 Ho).
  assert (Hn0 : (- 0)%Q == 0) by ring.
  assert (Hflip : Qle (4 * (- s) * s) 0)
    by exact (sp2_qle_eq_r _ _ _ Hn0 Hflip0).
  assert (Hza : (4 * (- s) * s == 0)%Q)
    by (apply Qle_antisym; [exact Hflip | exact Hg]).
  (* Pure Qeq chain back to the negated form. *)
  assert (Hneg : (- (4 * (s * s)))%Q == 0)
    by exact (Qeq_trans _ _ _ (Qeq_sym _ _ Hid2) Hza).
  assert (H4 : (4 * (s * s))%Q == 0).
  { pose proof (Qopp_involutive (4 * (s * s))%Q) as Hi.
    rewrite Hneg in Hi.
    assert (Hn0b : (- 0)%Q == 0) by ring.
    rewrite Hn0b in Hi. exact (Qeq_sym _ _ Hi). }
  (* Multiplication by 1/4: 4*s^2 = 0 gives s^2 = 0 gives s = 0. *)
  assert (Hm : ((1#4) * (4 * (s * s)))%Q == 0).
  { rewrite H4. apply Qmult_0_r. }
  assert (Has : ((1#4) * (4 * (s * s)))%Q == (((1#4) * 4) * (s * s))%Q)
    by ring.
  rewrite Has in Hm.
  assert (Hunit : (((1#4) * 4)%Q) == 1) by reflexivity.
  rewrite Hunit, Qmult_1_l in Hm.
  exact (syb_qsq0_inv s (qid_intro _ _ Hm)).
Qed.

(* ===== Slot 3: rate interface, single-step and n-step defect laws ===== *)

(* Single-step defect: ||rot p||^2 = ||p||^2 - qgap(c^2+s^2, 1) * ||p||^2.
   The amplification form meets the spectral gap 1 - D at the unit point. *)
Theorem syb_rot_qgap_defect : forall (c s : Q) (p : (Q * Q)%type),
  QId (norms2 (rot c s p))
      (norms2 p - sp2_qgap (c * c + s * s) 1 * norms2 p).
Proof.
  intros c s p.
  assert (Hamp : norms2 (rot c s p) == (c * c + s * s) * norms2 p)
    by exact (qeqT_imp_qeq _ _ (qid_elim _ _ (srs_rot_amp c s p))).
  apply qid_intro. unfold sp2_qgap. rewrite Hamp. ring.
Qed.

(* n-step defect: ||rot^n p||^2 = ||p||^2 - qgap * geomsum_n * ||p||^2,
   the true combination of the exact rate law with the geometric sum. *)
Theorem syb_power_qgap_defect : forall (n : nat) (c s : Q) (p : (Q * Q)%type),
  QId (norms2 (srs_rot_pow n c s p))
      (norms2 p - sp2_qgap (c * c + s * s) 1
                   * syb_geomsum n (c * c + s * s) * norms2 p).
Proof.
  intros n c s p.
  assert (Hex : norms2 (srs_rot_pow n c s p)
                == srs_qnpow n (c * c + s * s) * norms2 p)
    by exact (qeqT_imp_qeq _ _ (qid_elim _ _ (srs_power_exact n c s p))).
  assert (Hg : 1 - srs_qnpow n (c * c + s * s)
               == (1 - (c * c + s * s)) * syb_geomsum n (c * c + s * s))
    by exact (qeqT_imp_qeq _ _
               (qid_elim _ _ (syb_geomsum_pow n (c * c + s * s)))).
  apply qid_intro. unfold sp2_qgap.
  rewrite Hex, Qmult_1_l, <- Hg. ring.
Qed.

(* Faithfulness of the bridge through the qgap slot: c^2+s^2 = 1 makes the
   gap vanish and the n-step defect law degenerate back to the rate law. *)
Theorem syb_power_isometry_via_qgap : forall (n : nat) (c s : Q)
    (p : (Q * Q)%type),
  QId (c * c + s * s) 1 ->
  QId (norms2 (srs_rot_pow n c s p)) (norms2 p).
Proof.
  intros n c s p H.
  assert (Hz : sp2_qgap (c * c + s * s) 1 == 0).
  { unfold sp2_qgap. rewrite (qeqT_imp_qeq _ _ (qid_elim _ _ H)). ring. }
  pose proof (qeqT_imp_qeq _ _
               (qid_elim _ _ (syb_power_qgap_defect n c s p))) as Hd.
  rewrite Hz in Hd.
  repeat rewrite Qmult_0_l in Hd.
  rewrite sp2_qminus_0_r in Hd.
  apply qid_intro. exact Hd.
Qed.

(* Contraction case: 0 <= q <= 1 (q := c^2+s^2) makes the defect
   nonnegative, restated on the qgap slot with QleT' entry and exit. *)
Theorem syb_contract_defect_nonneg : forall (n : nat) (c s : Q)
    (p : (Q * Q)%type),
  QleT' (c * c + s * s) 1 -> QleT' 0 (c * c + s * s) ->
  QleT' 0 (sp2_qgap (c * c + s * s) 1
           * syb_geomsum n (c * c + s * s) * norms2 p).
Proof.
  intros n c s p H1 H0.
  assert (Hq1 : Qle (c * c + s * s) 1) by (apply QleT'_to_Qle; exact H1).
  assert (Hq0 : Qle 0 (c * c + s * s)) by (apply QleT'_to_Qle; exact H0).
  assert (Hu : (1 * 1)%Q == 1) by reflexivity.
  assert (Hle : Qle (c * c + s * s) (1 * 1))
    by exact (sp2_qle_eq_r _ _ _ Hu Hq1).
  assert (Hgap : Qle 0 (sp2_qgap (c * c + s * s) 1))
    by exact (sp2_qgap_ge0 _ _ Hle).
  apply Qle_to_QleT'.
  apply Qmult_le_0_compat.
  - apply Qmult_le_0_compat;
      [exact Hgap
       | exact (QleT'_to_Qle _ _ (syb_geomsum_nn n (c * c + s * s) H0))].
  - exact (QleT'_to_Qle _ _ (srs_norms2_nonneg p)).
Qed.

(* ===== Closing bridge: the three slots assembled ===== *)

Theorem syb_spec_bridge : forall c s t : Q,
  And (* slot 1: characteristic polynomial identity on the Q ring *)
      (QId ((t - c) * (t - c) + s * s)
           (t * t - 2 * (c * t) + (c * c + s * s)))
      (And (* slot 2: symmetric slot value, true discriminant, and the
              slot-agreement obstruction *)
        (And (QId (sp2_qdisc c c (- s)) (4 * (s * s)))
             (And (QId ((c - c) * (c - c) + 4 * (- s) * s) (-4 * (s * s)))
                  (QId (sp2_qdisc c c (- s))
                       ((c - c) * (c - c) + 4 * (- s) * s) -> QId s 0)))
        (* slot 3: single-step defect law on the qgap slot *)
        (forall p : (Q * Q)%type,
           QId (norms2 (rot c s p))
               (norms2 p - sp2_qgap (c * c + s * s) 1 * norms2 p))).
Proof.
  intros c s t. split.
  - exact (syb_charpoly c s t).
  - split.
    + split.
      * exact (syb_qdisc_slot_rot c s).
      * split.
        -- exact (syb_chardisc_rot c s).
        -- exact (syb_slot_agree c s).
    + exact (syb_rot_qgap_defect c s).
Qed.

End SymplecticRotationBridge.

(* ===== Assumption audit: one line per lemma and theorem ===== *)

Print Assumptions srs_rot_characterization.
Print Assumptions srs_rot_amp.
Print Assumptions srs_qnpow_one.
Print Assumptions srs_power_exact.
Print Assumptions srs_power_exact_gen.
Print Assumptions srs_power_rate.
Print Assumptions srs_qsq_nonneg.
Print Assumptions srs_norms2_nonneg.
Print Assumptions srs_qnpow_nn.
Print Assumptions srs_qnpow_bnd.
Print Assumptions srs_power_contract.
Print Assumptions srs_pair_sym.
Print Assumptions srs_pair_trans.
Print Assumptions srs_pair_rot_cong.
Print Assumptions srs_pow_closed.
Print Assumptions srs_pow_norm_transfer.
Print Assumptions srs_renorm_rate.
Print Assumptions srs_deficit_eq.
Print Assumptions syb_qsq0_inv.
Print Assumptions syb_geomsum_pow.
Print Assumptions syb_qnpow_nn.
Print Assumptions syb_geomsum_nn.
Print Assumptions syb_charpoly.
Print Assumptions syb_charpoly_unit.
Print Assumptions syb_root_forces_degenerate.
Print Assumptions syb_symplectic_isometry.
Print Assumptions syb_chardisc_gen.
Print Assumptions syb_chardisc_rot.
Print Assumptions syb_qdisc_slot_rot.
Print Assumptions syb_slot_agree.
Print Assumptions syb_negdisc_degenerate.
Print Assumptions syb_rot_qgap_defect.
Print Assumptions syb_power_qgap_defect.
Print Assumptions syb_power_isometry_via_qgap.
Print Assumptions syb_contract_defect_nonneg.
Print Assumptions syb_spec_bridge.
