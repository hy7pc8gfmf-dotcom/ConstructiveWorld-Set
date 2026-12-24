(* Mission. Tailchain leaf/corollary face.
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import QArith.QArith QArith.Qround QArith.Qabs.
From Stdlib Require Import ZArith.
From Stdlib Require Import Lia Lqa.

Require Import cwb_cp89_lnkit.

Open Scope Q_scope.

(* ==================== 1. arithmetic of the proofs ==================== *)

(* Working steps of the proofs.  The comparisons here are stated in Prop,
   as in the arithmetic helpers of the kit.  No statement outside of this
   inner module uses them in its statement. *)
Module tlS_arith.

  (* A positive factor cancels on both sides of a non-strict comparison. *)
  Lemma cancel_le : forall a b w : Q, (0 < w)%Q -> (a * w <= b * w)%Q -> (a <= b)%Q.
  Proof.
    intros a b w Hw Hmul.
    destruct (Qlt_le_dec b a) as [Hba | Hab].
    - exfalso.
      assert (Hs : (b * w < a * w)%Q) by (apply Qmult_lt_compat_r; assumption).
      lra.
    - exact Hab.
  Qed.

  (* A positive factor cancels on both sides of a strict comparison. *)
  Lemma cancel_lt : forall a b w : Q, (0 < w)%Q -> (a * w < b * w)%Q -> (a < b)%Q.
  Proof.
    intros a b w Hw Hmul.
    destruct (Qlt_le_dec a b) as [Hab | Hba].
    - exact Hab.
    - exfalso.
      assert (Hs : (b * w <= a * w)%Q)
        by (apply Qmult_le_compat_r; [ exact Hba | apply Qlt_le_weak; exact Hw ]).
      lra.
  Qed.

  Lemma div_mul : forall x w : Q, ~ w == 0 -> (x / w * w == x)%Q.
  Proof. intros x w Hw. rewrite Qmult_comm. apply Qmult_div_r. exact Hw. Qed.

  (* One positive denominator on both sides of a non-strict comparison. *)
  Lemma same_den : forall a b w : Q, (0 < w)%Q -> (a <= b)%Q -> (a / w <= b / w)%Q.
  Proof.
    intros a b w Hw Hab.
    assert (Hnz : ~ w == 0) by (intro Hc; lra).
    destruct (Qlt_le_dec (b / w) (a / w)) as [Hlt | Hle].
    - exfalso.
      assert (Hs : (b / w * w < a / w * w)%Q) by (apply Qmult_lt_compat_r; assumption).
      rewrite (div_mul b w Hnz), (div_mul a w Hnz) in Hs.
      lra.
    - exact Hle.
  Qed.

  (* A nonnegative factor on the left of a non-strict comparison. *)
  Lemma mult_le_l : forall x y z : Q, (0 <= z)%Q -> (x <= y)%Q -> (z * x <= z * y)%Q.
  Proof.
    intros x y z Hz Hxy.
    assert (H := Qmult_le_compat_r x y z Hxy Hz).
    lra.
  Qed.

  (* The first product of the paper: ([u] + 1/2) * ({u} / [u]) = {u} + {u} / (2 [u]). *)
  Lemma fact_F1 : forall n u1 : Q, (0 < n)%Q ->
    ((n + (1 # 2)) * (u1 / n) == u1 + u1 / (2 * n))%Q.
  Proof. intros n u1 Hn. field. lra. Qed.

  (* The second product of the paper: {u} - ([u] + 1/2) * ({u} / u) <= {u} / (2 u).
     The paper argues with [u] + 1/2 >= u - 1/2 and
     (u - 1/2) * ({u} / u) = {u} - {u} / (2 u). *)
  Lemma fact_F2 : forall n u u1 : Q,
    (0 < u)%Q -> (0 <= u1)%Q -> (u1 <= 1)%Q -> (u == n + u1)%Q ->
    ((u1 - (n + (1 # 2)) * (u1 / u) <= u1 / (2 * u))%Q).
  Proof.
    intros n u u1 Hu Hu1 Hu1le Heq.
    assert (Hnz : ~ u == 0) by (intro Hc; lra).
    assert (Hz : (0 <= u1 / u)%Q).
    { destruct (Qlt_le_dec (u1 / u) 0) as [Hneg | Hpos].
      - exfalso.
        assert (Hs : (u1 / u * u < 0 * u)%Q) by (apply Qmult_lt_compat_r; assumption).
        rewrite div_mul in Hs by exact Hnz. lra.
      - exact Hpos. }
    assert (Hstep : ((u - (1 # 2)) * (u1 / u) <= (n + (1 # 2)) * (u1 / u))%Q)
      by (apply Qmult_le_compat_r; lra).
    assert (Hid : ((u - (1 # 2)) * (u1 / u) == u1 - u1 / (2 * u))%Q) by (field; lra).
    lra.
  Qed.

  (* The lower comparison of (2.10): - 1 / u <= - {u} / (2 [u]). *)
  Lemma fact_G1 : forall n u u1 : Q,
    (1 <= n)%Q -> (0 < u)%Q -> (0 <= u1)%Q -> (u1 <= 1)%Q -> (u == n + u1)%Q ->
    (-(1 / u) <= -(u1 / (2 * n)))%Q.
  Proof.
    intros n u u1 Hn Hu Hu1 Hu1le Heq.
    assert (Hw : (0 < 2 * n * u)%Q) by (apply Qmult_lt_0_compat; lra).
    assert (I1 : (u1 / (2 * n) * (2 * n * u) == u1 * u)%Q) by (field; lra).
    assert (I2 : (1 / u * (2 * n * u) == 2 * n)%Q) by (field; lra).
    apply Qopp_le_compat.
    apply (cancel_le (u1 / (2 * n)) (1 / u) (2 * n * u) Hw).
    rewrite I1, I2.
    assert (Hm : (u1 * u <= 1 * u)%Q) by (apply Qmult_le_compat_r; lra).
    lra.
  Qed.

  (* The upper comparison of (2.10): 1 / (4 [u]) + {u} / (2 u) < 1 / u. *)
  Lemma fact_G2 : forall n u u1 : Q,
    (1 <= n)%Q -> (0 < u)%Q -> (0 <= u1)%Q -> (u1 < 1)%Q -> (u == n + u1)%Q ->
    (1 / (4 * n) + u1 / (2 * u) < 1 / u)%Q.
  Proof.
    intros n u u1 Hn Hu Hu1 Hu1lt Heq.
    assert (Hw : (0 < 4 * n * u)%Q) by (apply Qmult_lt_0_compat; lra).
    assert (I3 : (1 / (4 * n) * (4 * n * u) == u)%Q) by (field; lra).
    assert (I4 : (u1 / (2 * u) * (4 * n * u) == 2 * n * u1)%Q) by (field; lra).
    assert (I5 : (1 / u * (4 * n * u) == 4 * n)%Q) by (field; lra).
    apply (cancel_lt (1 / (4 * n) + u1 / (2 * u)) (1 / u) (4 * n * u) Hw).
    rewrite Qmult_plus_distr_l, I3, I4, I5.
    assert (Hm : (u1 * (2 * n) < 1 * (2 * n))%Q) by (apply Qmult_lt_compat_r; lra).
    lra.
  Qed.

End tlS_arith.

(* ==================== 2. the unit split ==================== *)

(* [u] and {u}: the integer part and the fractional part of a rational. *)
Definition tlS_fl (u : Q) : Q := inject_Z (Qfloor u).
Definition tlS_fr (u : Q) : Q := u - tlS_fl u.

(* Step (i): for u > 1 the rational u splits as u = [u] + {u} with an
   integer part at least 1 and a fractional part in [0, 1). *)
Lemma tlS_split : forall u : Q, QltT 1 u ->
  (QleT' 1 (tlS_fl u)) * (QeqT u (tlS_fl u + tlS_fr u)) *
  (QleT' 0 (tlS_fr u)) * (QltT (tlS_fr u) 1).
Proof.
  intros u Hu.
  apply qltT_imp_lt in Hu.
  assert (Hle : (tlS_fl u <= u)%Q) by (unfold tlS_fl; apply Qfloor_le).
  assert (Hlt : (u < tlS_fl u + 1)%Q).
  { pose proof (Qlt_floor u) as H. unfold tlS_fl. rewrite inject_Z_plus in H. exact H. }
  assert (Hone : Qfloor 1 = 1%Z) by (rewrite <- Qfloor_Z; reflexivity).
  assert (Hz : (1 <= Qfloor u)%Z).
  { rewrite <- Hone. apply Qfloor_resp_le. apply Qlt_le_weak. exact Hu. }
  rewrite Zle_Qle in Hz.
  assert (Hf : (1 <= tlS_fl u)%Q) by (unfold tlS_fl; exact Hz).
  split; [ split; [ split | idtac ] | idtac ].
  - apply le_imp_qleT. exact Hf.
  - apply qeq_imp_qeqT. unfold tlS_fr. ring.
  - apply le_imp_qleT. unfold tlS_fr. lra.
  - apply qlt_imp_qltT. unfold tlS_fr. lra.
Qed.

(* ==================== 3. the atanh bracket family ==================== *)

(* The kit carries the odd partial sums atanhQ_sum K t and the remainder
   atanhQ_tail K t of the series of log ((1 + t) / (1 - t)).  The two terms
   that this module needs are written out here as exact identities. *)
Lemma tlS_atanhQ_sum_1 : forall t : Q, QeqT (atanhQ_sum 1 t) t.
Proof.
  intro t. apply qeq_imp_qeqT.
  unfold atanhQ_sum, qpow_nat, rcp, recip1, rpn. cbn. ring.
Qed.

Lemma tlS_atanhQ_tail_0 : forall t : Q, QeqT (atanhQ_tail 0 t) (t / (1 - t * t)).
Proof.
  intro t. apply qeq_imp_qeqT.
  unfold atanhQ_tail, qpow_nat, rcp, recip1, rpn. cbn.
  rewrite !Qmult_1_r. reflexivity.
Qed.

(* The substitution t = (x - 1) / (x + 1) turns the series of
   log ((1 + t) / (1 - t)) into the series of log x.  The lower edge is
   twice the partial sum, the upper edge is twice the partial sum plus
   twice the remainder.  The bridge law of the kit reads
   tlS_lb K x <= log x <= tlS_ub K x at every depth K for x >= 1. *)
Definition tlS_at (x : Q) : Q := (x - 1) / (x + 1).
Definition tlS_lb (K : nat) (x : Q) : Q := 2 * atanhQ_sum K (tlS_at x).
Definition tlS_ub (K : nat) (x : Q) : Q :=
  2 * (atanhQ_sum K (tlS_at x) + atanhQ_tail K (tlS_at x)).

Lemma tlS_lb_0 : forall x : Q, QeqT (tlS_lb 0 x) 0.
Proof. intro x. apply qeq_imp_qeqT. reflexivity. Qed.

Lemma tlS_lb_1 : forall x : Q, QeqT (tlS_lb 1 x) (2 * (x - 1) / (x + 1)).
Proof.
  intro x. apply qeq_imp_qeqT. unfold tlS_lb, tlS_at.
  rewrite (qeqT_imp_qeq _ _ (tlS_atanhQ_sum_1 ((x - 1) / (x + 1)))).
  unfold Qdiv. ring.
Qed.

Lemma tlS_ub_0 : forall x : Q, (0 < x)%Q -> QeqT (tlS_ub 0 x) ((x * x - 1) / (2 * x)).
Proof.
  intros x Hx. apply qeq_imp_qeqT. unfold tlS_ub, tlS_at.
  rewrite (qeqT_imp_qeq _ _ (tlS_atanhQ_tail_0 ((x - 1) / (x + 1)))).
  cbn [atanhQ_sum].
  field. lra.
Qed.

(* The depth 1 lower edge and the depth 0 upper edge are nested, by the
   one-step face ln_atanh_upper of the kit at K = 0. *)
Lemma tlS_bracket_nest : forall x : Q, (1 <= x)%Q -> QleT' (tlS_lb 1 x) (tlS_ub 0 x).
Proof.
  intros x Hx.
  assert (Hnz : ~ x + 1 == 0) by (intro Hc; lra).
  assert (Ht0 : QleT' 0 (tlS_at x)).
  { unfold tlS_at, Qdiv.
    apply cp89_qle_div_r; lra. }
  assert (Hw : (0 < x + 1)%Q) by lra.
  assert (Ht1 : QltT (tlS_at x) 1).
  { apply qlt_imp_qltT.
    apply (tlS_arith.cancel_lt (tlS_at x) 1 (x + 1) Hw).
    unfold tlS_at. rewrite tlS_arith.div_mul by exact Hnz. lra. }
  pose proof (ln_atanh_upper (tlS_at x) 0 Ht0 Ht1) as Hnest.
  apply qleT_imp_le in Hnest.
  unfold tlS_lb, tlS_ub. apply le_imp_qleT. lra.
Qed.

(* ==================== 4. the log-split step ==================== *)

(* The split interval of the paper: {u}/u <= log u - log [u] <= {u}/[u]. *)
Definition tlS_split_lo (u : Q) : Q := tlS_fr u / u.
Definition tlS_split_hi (u : Q) : Q := tlS_fr u / tlS_fl u.

(* Step (ii), bracket form.  The difference log u - log [u] is the
   logarithm of the ratio u / [u].  The canonical bracket of that ratio,
   taken at depth 1 on the lower side and at depth 0 on the upper side,
   lies inside the split interval.  With tlS_bracket_nest the two edges
   enclose one and the same value, so the mixed validity of the family
   gives the split inequality.  The upper edge is the bracket reading of
   log (1 + t) <= t at t = {u} / [u]; the lower edge is the reading of
   the same inequality at t = - {u} / u, which gives
   log u - log [u] >= {u} / u. *)
Lemma tlS_log_split : forall u : Q, QltT 1 u ->
  (QleT' (tlS_split_lo u) (tlS_lb 1 (u / tlS_fl u))) *
  (QleT' (tlS_ub 0 (u / tlS_fl u)) (tlS_split_hi u)).
Proof.
  intros u Hu.
  destruct (tlS_split u Hu) as [[[Hn Heq] Hu10] Hu11].
  apply qleT_imp_le in Hn. apply qeqT_imp_qeq in Heq.
  apply qleT_imp_le in Hu10. apply qltT_imp_lt in Hu11.
  assert (Hn0 : (0 < tlS_fl u)%Q) by lra.
  assert (Hu0 : (0 < u)%Q) by lra.
  assert (Hup : (0 < u / tlS_fl u)%Q).
  { unfold Qdiv.
    apply Qmult_lt_0_compat; [ exact Hu0 | apply cp89_qinv_lt0; exact Hn0 ]. }
  assert (Hw1 : (0 < u * (u + tlS_fl u))%Q) by (apply Qmult_lt_0_compat; lra).
  assert (Hw2 : (0 < 2 * u * tlS_fl u)%Q).
  { apply Qmult_lt_0_compat; [ apply Qmult_lt_0_compat; lra | lra ]. }
  (* the closed forms of the canonical bracket at the ratio u / [u] *)
  assert (E1 : (tlS_lb 1 (u / tlS_fl u) == 2 * (u - tlS_fl u) / (u + tlS_fl u))%Q).
  { rewrite (qeqT_imp_qeq _ _ (tlS_lb_1 (u / tlS_fl u))). field. lra. }
  assert (E2 : (tlS_ub 0 (u / tlS_fl u)
                == (u - tlS_fl u) * (u + tlS_fl u) / (2 * u * tlS_fl u))%Q).
  { rewrite (qeqT_imp_qeq _ _ (tlS_ub_0 (u / tlS_fl u) Hup)). field. lra. }
  (* the four terms over common positive denominators *)
  assert (Ea : (tlS_fr u / u == tlS_fr u * (u + tlS_fl u) / (u * (u + tlS_fl u)))%Q)
    by (field; lra).
  assert (Eb : (2 * (u - tlS_fl u) / (u + tlS_fl u)
                == 2 * (u - tlS_fl u) * u / (u * (u + tlS_fl u)))%Q) by (field; lra).
  assert (Ec : (tlS_fr u / tlS_fl u == tlS_fr u * (2 * u) / (2 * u * tlS_fl u))%Q)
    by (field; lra).
  (* the polynomial core: {u} * ([u] + u) <= 2 * {u} * u, that is [u] <= u *)
  assert (Hcore : (tlS_fr u * (u + tlS_fl u) <= 2 * tlS_fr u * u)%Q).
  { assert (Hm : (tlS_fl u * tlS_fr u <= u * tlS_fr u)%Q)
      by (apply Qmult_le_compat_r; lra).
    lra. }
  split.
  - apply le_imp_qleT. rewrite E1, Ea, Eb.
    apply tlS_arith.same_den; [ exact Hw1 | exact Hcore ].
  - apply le_imp_qleT. rewrite E2, Ec.
    apply tlS_arith.same_den; [ exact Hw2 | ].
    assert (Hu1 : (u - tlS_fl u == tlS_fr u)%Q) by lra.
    rewrite Hu1. lra.
Qed.

(* The shape of the split step matters.  The inequality
   lb(u) - ub([u]) <= {u} / u, with separate brackets at u and at [u],
   does not hold for the canonical family: at u = 3 / 2 with depths 1
   and 0 the left side is 2 / 5 and the right side is 1 / 3. *)
Lemma tlS_separate_split_refuted :
  QltT (tlS_split_lo (3 # 2)) (tlS_lb 1 (3 # 2) - tlS_ub 0 (tlS_fl (3 # 2))).
Proof. apply qltT_of. vm_compute. reflexivity. Qed.

(* ==================== 5. the Stirling main-term quantity in bracket form ==================== *)

(* [u]! as a rational. *)
Fixpoint tlS_factN (k : nat) : Q :=
  match k with
  | O => 1
  | S m => inject_Z (Z.of_nat (S m)) * tlS_factN m
  end.

Definition tlS_fact (u : Q) : Q := tlS_factN (Z.to_nat (Qfloor u)).

(* The main term ([u] + 1/2) * log [u] - [u] + (1/2) * log 2 pi of (2.8)
   between the edges b and w of the two logarithms. *)
Definition tlS_main_hi (n b_hi w_hi : Q) : Q := (n + (1 # 2)) * b_hi - n + (1 # 2) * w_hi.
Definition tlS_main_lo (n b_lo w_lo : Q) : Q := (n + (1 # 2)) * b_lo - n + (1 # 2) * w_lo.

(* (2.8) in bracket form, the Stirling main-term quantity.  The pair
   (lo, hi) brackets the logarithm at the rational points [u]! and [u],
   the pair (w_lo, w_hi) brackets the logarithm of 2 pi.  The paper writes
   log [u]! = ([u] + 1/2) log [u] - [u] + (1/2) log 2 pi + rho(u) with
   0 < rho(u) < 1 / (4 [u]).  The residual rho(u) has the bracket
   [lo ([u]!) - main_hi, hi ([u]!) - main_lo], and the condition below
   places that bracket inside the interval (0, 1 / (4 [u])). *)
Definition tlS_hyp_stirling (lo hi : Q -> Q) (w_lo w_hi : Q) (u : Q) : Set :=
  (QltT 0 (lo (tlS_fact u) - tlS_main_hi (tlS_fl u) (hi (tlS_fl u)) w_hi)) *
  (QltT (hi (tlS_fact u) - tlS_main_lo (tlS_fl u) (lo (tlS_fl u)) w_lo)
        (1 / (4 * tlS_fl u))).

(* The bracket of log [u] moved by the split interval.  By the split step
   it brackets log u as well: log u = log [u] + (log u - log [u]). *)
Definition tlS_shift_lo (lo : Q -> Q) (u : Q) : Q := lo (tlS_fl u) + tlS_split_lo u.
Definition tlS_shift_hi (hi : Q -> Q) (u : Q) : Q := hi (tlS_fl u) + tlS_split_hi u.

(* The error bracket of (2.9): log [u]! - (([u] + 1/2) * log u - u +
   (1/2) * log 2 pi) between the edges a, c and w. *)
Definition tlS_err_lo (n a c_hi u w_hi : Q) : Q :=
  a - ((n + (1 # 2)) * c_hi - u + (1 # 2) * w_hi).
Definition tlS_err_hi (n a c_lo u w_lo : Q) : Q :=
  a - ((n + (1 # 2)) * c_lo - u + (1 # 2) * w_lo).

(* The error bracket of (2.9) as the paper derives it: rho(u) + {u} -
   ([u] + 1/2) (log u - log [u]), with rho(u) in the residual bracket of
   (2.8) and log u - log [u] in the split interval. *)
Definition tlS_eps_lo (lo hi : Q -> Q) (w_hi : Q) (u : Q) : Q :=
  tlS_err_lo (tlS_fl u) (lo (tlS_fact u)) (tlS_shift_hi hi u) u w_hi.
Definition tlS_eps_hi (lo hi : Q -> Q) (w_lo : Q) (u : Q) : Q :=
  tlS_err_hi (tlS_fl u) (hi (tlS_fact u)) (tlS_shift_lo lo u) u w_lo.

(* The derivation on the edges.  The main-term residual of (2.8) lies in
   (0, 1 / (4 [u])), the edges c of log u lie between the edges b of
   log [u] moved by the split interval, hence the error bracket of (2.9)
   lies in (- {u} / (2 [u]), 1 / (4 [u]) + {u} / (2 u)).  The paper
   bounds the product ([u] + 1/2) (log u - log [u]) from above by
   {u} + {u} / (2 [u]) and from below by {u} - {u} / (2 u). *)
Lemma tlS_core_bounds : forall (u a_lo a_hi b_lo b_hi c_lo c_hi w_lo w_hi : Q),
  QltT 1 u ->
  QleT' (b_lo + tlS_split_lo u) c_lo ->
  QleT' c_hi (b_hi + tlS_split_hi u) ->
  QltT 0 (a_lo - tlS_main_hi (tlS_fl u) b_hi w_hi) ->
  QltT (a_hi - tlS_main_lo (tlS_fl u) b_lo w_lo) (1 / (4 * tlS_fl u)) ->
  (QltT (- (tlS_fr u / (2 * tlS_fl u))) (tlS_err_lo (tlS_fl u) a_lo c_hi u w_hi)) *
  (QltT (tlS_err_hi (tlS_fl u) a_hi c_lo u w_lo)
        (1 / (4 * tlS_fl u) + tlS_fr u / (2 * u))).
Proof.
  intros u a_lo a_hi b_lo b_hi c_lo c_hi w_lo w_hi Hu Hs1 Hs2 Hh1 Hh2.
  destruct (tlS_split u Hu) as [[[Hn Heq] Hu10] Hu11].
  apply qleT_imp_le in Hn. apply qeqT_imp_qeq in Heq.
  apply qleT_imp_le in Hu10. apply qltT_imp_lt in Hu11.
  apply qleT_imp_le in Hs1. apply qleT_imp_le in Hs2.
  apply qltT_imp_lt in Hh1. apply qltT_imp_lt in Hh2.
  assert (Hn0 : (0 < tlS_fl u)%Q) by lra.
  assert (Hu0 : (0 < u)%Q) by lra.
  unfold tlS_main_hi, tlS_main_lo, tlS_err_lo, tlS_err_hi, tlS_split_lo, tlS_split_hi in *.
  pose proof (tlS_arith.fact_F1 (tlS_fl u) (tlS_fr u) Hn0) as HF1.
  pose proof (tlS_arith.fact_F2 (tlS_fl u) u (tlS_fr u) Hu0 Hu10 (Qlt_le_weak _ _ Hu11) Heq)
    as HF2.
  assert (Hm2 : ((tlS_fl u + (1 # 2)) * (c_hi - b_hi)
                 <= (tlS_fl u + (1 # 2)) * (tlS_fr u / tlS_fl u))%Q).
  { apply tlS_arith.mult_le_l; lra. }
  assert (Hm1 : ((tlS_fl u + (1 # 2)) * (tlS_fr u / u)
                 <= (tlS_fl u + (1 # 2)) * (c_lo - b_lo))%Q).
  { apply tlS_arith.mult_le_l; lra. }
  split; apply qlt_imp_qltT; lra.
Qed.

(* ==================== 6. the faces (2.9) and (2.10) ==================== *)

(* (2.9).  For every bracket pair that satisfies the Stirling main-term
   bound, the error bracket lies in
   (- {u} / (2 [u]), 1 / (4 [u]) + {u} / (2 u)).  The only input that is
   not proved here is the Stirling main-term bound. *)
Lemma tlS_eps1_bounds : forall (lo hi : Q -> Q) (w_lo w_hi u : Q),
  QltT 1 u ->
  tlS_hyp_stirling lo hi w_lo w_hi u ->
  (QltT (- (tlS_fr u / (2 * tlS_fl u))) (tlS_eps_lo lo hi w_hi u)) *
  (QltT (tlS_eps_hi lo hi w_lo u)
        (1 / (4 * tlS_fl u) + tlS_fr u / (2 * u))).
Proof.
  intros lo hi w_lo w_hi u Hu Hh.
  apply (tlS_core_bounds u (lo (tlS_fact u)) (hi (tlS_fact u)) (lo (tlS_fl u)) (hi (tlS_fl u))
           (tlS_shift_lo lo u) (tlS_shift_hi hi u) w_lo w_hi Hu).
  - apply le_imp_qleT. apply Qle_refl.
  - apply le_imp_qleT. apply Qle_refl.
  - exact (fst Hh).
  - exact (snd Hh).
Qed.

(* (2.10).  For every bracket pair that satisfies the Stirling main-term
   bound, the error bracket lies in (- 1 / u, 1 / u). *)
Lemma tlS_eps_lt_inv : forall (lo hi : Q -> Q) (w_lo w_hi u : Q),
  QltT 1 u ->
  tlS_hyp_stirling lo hi w_lo w_hi u ->
  (QltT (- (1 / u)) (tlS_eps_lo lo hi w_hi u)) *
  (QltT (tlS_eps_hi lo hi w_lo u) (1 / u)).
Proof.
  intros lo hi w_lo w_hi u Hu Hh.
  destruct (tlS_eps1_bounds lo hi w_lo w_hi u Hu Hh) as [Hl Hr].
  destruct (tlS_split u Hu) as [[[Hn Heq] Hu10] Hu11].
  apply qleT_imp_le in Hn. apply qeqT_imp_qeq in Heq.
  apply qleT_imp_le in Hu10. apply qltT_imp_lt in Hu11.
  apply qltT_imp_lt in Hl. apply qltT_imp_lt in Hr.
  assert (Hu0 : (0 < u)%Q) by lra.
  pose proof (tlS_arith.fact_G1 (tlS_fl u) u (tlS_fr u) Hn Hu0 Hu10 (Qlt_le_weak _ _ Hu11) Heq)
    as HG1.
  pose proof (tlS_arith.fact_G2 (tlS_fl u) u (tlS_fr u) Hn Hu0 Hu10 Hu11 Heq) as HG2.
  split; apply qlt_imp_qltT; lra.
Qed.

(* The literal form of (2.10): every rational value inside the error
   bracket has absolute value below 1 / u. *)
Lemma tlS_eps_lt_inv_abs : forall (lo hi : Q -> Q) (w_lo w_hi u e : Q),
  QltT 1 u ->
  tlS_hyp_stirling lo hi w_lo w_hi u ->
  QleT' (tlS_eps_lo lo hi w_hi u) e ->
  QleT' e (tlS_eps_hi lo hi w_lo u) ->
  QltT (Qabs e) (1 / u).
Proof.
  intros lo hi w_lo w_hi u e Hu Hh Hlo Hhi.
  destruct (tlS_eps_lt_inv lo hi w_lo w_hi u Hu Hh) as [Hl Hr].
  apply qltT_imp_lt in Hl. apply qltT_imp_lt in Hr.
  apply qleT_imp_le in Hlo. apply qleT_imp_le in Hhi.
  apply qlt_imp_qltT.
  destruct (Qlt_le_dec e 0) as [Hneg | Hpos].
  - rewrite (Qabs_neg e (Qlt_le_weak _ _ Hneg)). lra.
  - rewrite (Qabs_pos e Hpos). lra.
Qed.

(* ==================== 7. the own bracket of log u ==================== *)

(* The split condition on a bracket pair at u: edge by edge, the own
   bracket of log u is above the moved lower edge of log [u] by at least
   {u} / u and below the moved upper edge by at most {u} / [u].  For the
   canonical family this is a condition on the depth, and it is not
   proved in this module. *)
Definition tlS_pair_split (lo hi : Q -> Q) (u : Q) : Set :=
  (QleT' (tlS_shift_lo lo u) (lo u)) * (QleT' (hi u) (tlS_shift_hi hi u)).

(* (2.9) for the own bracket of the pair. *)
Lemma tlS_eps1_bounds_own : forall (lo hi : Q -> Q) (w_lo w_hi u : Q),
  QltT 1 u ->
  tlS_pair_split lo hi u ->
  tlS_hyp_stirling lo hi w_lo w_hi u ->
  (QltT (- (tlS_fr u / (2 * tlS_fl u)))
        (tlS_err_lo (tlS_fl u) (lo (tlS_fact u)) (hi u) u w_hi)) *
  (QltT (tlS_err_hi (tlS_fl u) (hi (tlS_fact u)) (lo u) u w_lo)
        (1 / (4 * tlS_fl u) + tlS_fr u / (2 * u))).
Proof.
  intros lo hi w_lo w_hi u Hu Hs Hh.
  exact (tlS_core_bounds u (lo (tlS_fact u)) (hi (tlS_fact u)) (lo (tlS_fl u)) (hi (tlS_fl u))
           (lo u) (hi u) w_lo w_hi Hu (fst Hs) (snd Hs) (fst Hh) (snd Hh)).
Qed.

(* (2.10) for the own bracket of the pair. *)
Lemma tlS_eps_lt_inv_own : forall (lo hi : Q -> Q) (w_lo w_hi u : Q),
  QltT 1 u ->
  tlS_pair_split lo hi u ->
  tlS_hyp_stirling lo hi w_lo w_hi u ->
  (QltT (- (1 / u)) (tlS_err_lo (tlS_fl u) (lo (tlS_fact u)) (hi u) u w_hi)) *
  (QltT (tlS_err_hi (tlS_fl u) (hi (tlS_fact u)) (lo u) u w_lo) (1 / u)).
Proof.
  intros lo hi w_lo w_hi u Hu Hs Hh.
  destruct (tlS_eps1_bounds_own lo hi w_lo w_hi u Hu Hs Hh) as [Hl Hr].
  destruct (tlS_split u Hu) as [[[Hn Heq] Hu10] Hu11].
  apply qleT_imp_le in Hn. apply qeqT_imp_qeq in Heq.
  apply qleT_imp_le in Hu10. apply qltT_imp_lt in Hu11.
  apply qltT_imp_lt in Hl. apply qltT_imp_lt in Hr.
  assert (Hu0 : (0 < u)%Q) by lra.
  pose proof (tlS_arith.fact_G1 (tlS_fl u) u (tlS_fr u) Hn Hu0 Hu10 (Qlt_le_weak _ _ Hu11) Heq)
    as HG1.
  pose proof (tlS_arith.fact_G2 (tlS_fl u) u (tlS_fr u) Hn Hu0 Hu10 Hu11 Heq) as HG2.
  split; apply qlt_imp_qltT; lra.
Qed.

(* The split condition is a genuine condition on the depth.  At
   u = 1000001 / 1000 the lower edge at u of the canonical family at
   depth 3 sits below the lower edge at [u] moved by {u} / u. *)
Lemma tlS_lb_3_gap :
  QltT (tlS_lb 3 (1000001 # 1000) - tlS_lb 3 1000) (tlS_split_lo (1000001 # 1000)).
Proof. apply qltT_of. vm_compute. reflexivity. Qed.

(* Hence the split condition fails for the canonical family at depth 3. *)
Lemma tlS_pair_split_refuted_depth_3 :
  tlS_pair_split (tlS_lb 3) (tlS_ub 3) (1000001 # 1000) -> Empty_set.
Proof.
  intros [Hlo _].
  unfold tlS_shift_lo in Hlo. apply qleT_imp_le in Hlo.
  change (tlS_fl (1000001 # 1000)) with 1000 in Hlo.
  pose proof tlS_lb_3_gap as Hgap. apply qltT_imp_lt in Hgap.
  exfalso. lra.
Qed.

(* ==================== 8. a consistency witness ==================== *)

(* The parameters of the faces are jointly satisfiable by the canonical
   family at an explicit depth and at a point that is not an integer.
   At u = 5 / 2 the unit split is [u] = 2, {u} = 1 / 2.  At depth 3 the
   canonical brackets read 842 / 1215 <= log 2 <= 23581 / 34020 and
   76926 / 84035 <= log (5 / 2) <= 431223 / 470596; with the bracket
   18378770664 / 10^10 <= log (2 pi) <= 18378770665 / 10^10 the residual
   bracket of (2.8) is about [0.04119, 0.04170], inside (0, 1 / 8), and
   the split condition holds.  All five comparisons close by
   vm_compute. *)
Lemma tlS_instance_canonical :
  QltT 1 (5 # 2) *
  tlS_pair_split (tlS_lb 3) (tlS_ub 3) (5 # 2) *
  tlS_hyp_stirling (tlS_lb 3) (tlS_ub 3)
    (18378770664 # 10000000000) (18378770665 # 10000000000) (5 # 2).
Proof.
  unfold tlS_pair_split, tlS_hyp_stirling, tlS_shift_lo, tlS_shift_hi,
         tlS_split_lo, tlS_split_hi, tlS_main_hi, tlS_main_lo,
         tlS_fl, tlS_fr, tlS_fact, tlS_lb, tlS_ub, tlS_at,
         atanhQ_sum, atanhQ_tail, qpow_nat, rcp, recip1, rpn.
  vm_compute.
  repeat (split || apply id_refl).
Qed.
