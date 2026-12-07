(* ===================================================================== *)
(* Module   : u5c_zeta2_gapA                                             *)
(* Mission.  Rate machinery for the Beukers 1979 zeta(2) series term      *)
(*   a(n,j) = C(n+j,n)*B(n+j,n)^2 (here zb2_term n j) and its partial     *)
(*   sums I(n,M) (here zb2_Isum).  Fully proved: the binomial             *)
(*   multiplication step C(n+j+1,n)*(j+1) = C(n+j,n)*(n+j+1); the exact   *)
(*   ratio law a(n,j+1)*(j+1)*(2n+j+2)^2 = a(n,j)*(n+j+1)^3 (cross-       *)
(*   multiplied QeqT carrier form); factor inequalities (n+j+1)(j+3) <=   *)
(*   (j+2)(2n+j+2) and, for n^2 <= j+1, (n+j+1)^2 <= (j+1)(2n+j+2);       *)
(*   per-step decay a(n,j+1)*(j+3) <= a(n,j)*(j+2) and monotonicity       *)
(*   a(n,j+1) <= a(n,j) beyond the threshold; the theta=1 tail machine    *)
(*   I(n,M) <= I(n,J) + (M-J)*a(n,J) (J <= M), instantiated at n = m+1,   *)
(*   J = m^2+2m toward the decay step zb2_dc_sep_small.  The series ratio *)
(*   tends to 1 (no theta<1 geometric tail exists); the sharp premise     *)
(*   I(m+1,M) <= (1/4)(1/10)^m needs a further signed bound, not closed.  *)
(* Dependencies.  S01_BaseRing (Id/And/NatLe); S02_CauchyComplete (QeqT/  *)
(*   QltT/QleT' bridges); S03_QExp (q_fact); S07_RealSetoidExpLog         *)
(*   (Id<->eq); BeukersLists (bkC, bkC_diag, bkC_pascal_shift);           *)
(*   abl_z2_itg_carrier (zb2_term, zb2_Isum, zb2_term_pos); Stdlib        *)
(*   QArith/Qfield/ZArith/Arith/Lia.                                      *)
(* References.  Beukers, A note on the irrationality of zeta(2) and       *)
(*   zeta(3), Bull. London Math. Soc. 11 (1979), series-ratio estimates.  *)
(* Constructivity.  All conclusion faces Set-carried: Q-order faces in    *)
(*   QeqT/QleT'/QltT, nat binomial facts in the Set identity type Id;     *)
(*   Prop only inside proof bodies (constructive splitters Nat.eq_dec/    *)
(*   Qlt_le_dec; lia/nia over Z after unfolding the Q order faces);       *)
(*   every lemma ends in Defined (no Qed, no vm_compute); zero axioms,    *)
(*   zero admits; Print Assumptions audit in the closing section.         *)
(* Build.  rocq c -native-compiler no -q -Q <Set Live root> "" u5c_zeta2_gapA.v *)
(* ===================================================================== *)
From Stdlib Require Import QArith.QArith ZArith.ZArith Arith.Arith Lia.
From Stdlib Require Import Setoid.
From Stdlib Require Import QArith.Qfield.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp S07_RealSetoidExpLog.
Require Import BeukersLists.
Require Import abl_z2_itg_carrier.

Open Scope Q_scope.

(* ===================================================================== *)
(* Section 0: Set-layer order atoms, cancellation and product monotonicity *)
(* ===================================================================== *)

(* Positivity of the rational image of a positive nat: k >= 1 -> 0 < k/1,
   stated on the Set-layer face QltT *)
Lemma zb2_ga_natpos_lt : forall k : nat, (1 <= k)%nat -> QltT 0 (Z.of_nat k # 1).
Proof.
  intro k. destruct k as [| k']; intro Hk.
  - exfalso. lia.
  - apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden]. lia.
Defined.

(* Nonnegativity of the rational image of a nat (all k): QleT' face *)
Lemma zb2_ga_natpos_ge : forall k : nat, QleT' 0 (Z.of_nat k # 1).
Proof.
  intro k. apply Qle_to_QleT'. unfold Qle. cbn [Qnum Qden]. lia.
Defined.

(* Positive-factor cancellation: 0 < c and a*c <= b*c imply a <= b
   (by contradiction: b < a preserves the strict order under * c) *)
Lemma zb2_ga_cancel_r : forall a b c : Q,
  QltT 0 c -> QleT' (a * c) (b * c) -> QleT' a b.
Proof.
  intros a b c Hc H. apply Qle_to_QleT'.
  destruct (Qlt_le_dec b a) as [Hlt | Hle].
  - exfalso.
    pose proof (Qmult_lt_compat_r b a c (QltT_to_Qlt _ _ Hc) Hlt) as Hlt2.
    exact (Qlt_not_le (b * c) (a * c) Hlt2 (QleT'_to_Qle _ _ H)).
  - exact Hle.
Defined.

(* Product monotonicity: 0 <= a, 0 <= c, a <= b, c <= d imply a*c <= b*d *)
Lemma zb2_ga_mult_le : forall a b c d : Q,
  QleT' 0 a -> QleT' 0 c -> QleT' a b -> QleT' c d -> QleT' (a * c) (b * d).
Proof.
  intros a b c d Ha Hc Hab Hcd. apply Qle_to_QleT'.
  assert (Hb0 : 0 <= b)
    by (apply (Qle_trans 0 a b);
        [ exact (QleT'_to_Qle _ _ Ha) | exact (QleT'_to_Qle _ _ Hab) ]).
  apply (Qle_trans (a * c) (b * c) (b * d)).
  - exact (Qmult_le_compat_r a b c (QleT'_to_Qle _ _ Hab) (QleT'_to_Qle _ _ Hc)).
  - assert (HE1 : b * c == c * b) by ring.
    assert (HE2 : b * d == d * b) by ring.
    rewrite HE1. rewrite HE2.
    exact (Qmult_le_compat_r c d b (QleT'_to_Qle _ _ Hcd) Hb0).
Defined.

(* ===================================================================== *)
(* Section 1: the binomial multiplication step (Pascal twin identities)   *)
(* ===================================================================== *)

(* Pascal step with a closed left side, carried by the Set identity type:
   C(n+1, j+1) = C(n, j) + C(n, j+1) (definitionally true) *)
Lemma zb2_ga_bkC_pascal : forall n j : nat,
  Id (bkC (Datatypes.S n) (Datatypes.S j))
     ((bkC n j + bkC n (Datatypes.S j))%nat).
Proof.
  intros n j. exact id_refl.
Defined.

(* Edge value: C(m+1, m) = m+1 (induction on m over the Pascal step and
   the diagonal piece bkC_diag of BeukersLists) *)
Lemma zb2_ga_bkC_edge : forall m : nat,
  Id (bkC (Datatypes.S m) m) (Datatypes.S m).
Proof.
  induction m as [| m IH].
  - exact id_refl.
  - apply RealSetoid.eq_Id.
    rewrite (RealSetoid.Id_eq _ _ (zb2_ga_bkC_pascal (Datatypes.S m) m)).
    rewrite (RealSetoid.Id_eq _ _ (bkC_diag (Datatypes.S m))).
    rewrite (RealSetoid.Id_eq _ _ IH). lia.
Defined.

(* Twin Pascal identities, joint induction on k (the induction invariant is
   the Set-level conjunction And of S01_BaseRing):
   H(k,r): C(k+1,r)*(k+1-r) = C(k,r)*(k+1);
   G(k,r): C(k+1,r+1)*(r+1) = C(k,r)*(k+1).
   Each step expands C(k+2,.) by the Pascal step and feeds the other twin
   at level k; the difference (k-j) is isolated as an atom p so the step
   becomes a pure multiplication-addition identity. *)
Lemma zb2_ga_bkC_HG : forall k : nat,
  And (forall r : nat, (r <= k)%nat ->
         Id ((bkC (Datatypes.S k) r * (Datatypes.S k - r))%nat)
            ((bkC k r * Datatypes.S k)%nat))
      (forall r : nat, (r <= k)%nat ->
         Id ((bkC (Datatypes.S k) (Datatypes.S r) * Datatypes.S r)%nat)
            ((bkC k r * Datatypes.S k)%nat)).
Proof.
  induction k as [| k IH].
  - split.
    + intros r Hr. assert (Hr0 : (r = 0)%nat) by lia. subst r.
      apply RealSetoid.eq_Id. cbn [bkC]. lia.
    + intros r Hr. assert (Hr0 : (r = 0)%nat) by lia. subst r.
      apply RealSetoid.eq_Id. cbn [bkC]. lia.
  - destruct IH as [IHh IHg]. split.
    + (* H(S k, r) *)
      intros r Hr. destruct r as [| j].
      * apply RealSetoid.eq_Id. cbn [bkC]. lia.
      * assert (Hjk : (j <= k)%nat) by lia.
        specialize (IHh j Hjk). specialize (IHg j Hjk).
        apply RealSetoid.eq_Id.
        rewrite (RealSetoid.Id_eq _ _ (zb2_ga_bkC_pascal (Datatypes.S k) j)).
        assert (Hsub : (Datatypes.S (Datatypes.S k) - Datatypes.S j
                      = Datatypes.S k - j)%nat) by lia.
        rewrite Hsub.
        assert (Hsp : (Datatypes.S (Datatypes.S k)
                     = Datatypes.S j + (Datatypes.S k - j))%nat) by lia.
        remember (Datatypes.S k - j)%nat as p eqn:Hpdef in *.
        rewrite Hsp, Nat.mul_add_distr_l, Nat.mul_add_distr_r,
                (RealSetoid.Id_eq _ _ IHh), (RealSetoid.Id_eq _ _ IHg). lia.
    + (* G(S k, r) *)
      intros r Hr. destruct (Nat.eq_dec r (Datatypes.S k)) as [Heq | Hne].
      * subst r. apply RealSetoid.eq_Id.
        rewrite (RealSetoid.Id_eq _ _ (bkC_diag (Datatypes.S (Datatypes.S k)))).
        rewrite (RealSetoid.Id_eq _ _ (bkC_diag (Datatypes.S k))). lia.
      * assert (Hrk : (r <= k)%nat) by lia.
        specialize (IHh r Hrk). specialize (IHg r Hrk).
        apply RealSetoid.eq_Id.
        rewrite (RealSetoid.Id_eq _ _ (zb2_ga_bkC_pascal (Datatypes.S k) r)).
        assert (Hsp : (Datatypes.S (Datatypes.S k)
                     = Datatypes.S r + (Datatypes.S k - r))%nat) by lia.
        remember (Datatypes.S k - r)%nat as p eqn:Hpdef in *.
        rewrite Hsp, Nat.mul_add_distr_l, Nat.mul_add_distr_r,
                (RealSetoid.Id_eq _ _ IHh), (RealSetoid.Id_eq _ _ IHg). lia.
Defined.

(* Multiplication step: C(n+j+1, n)*(j+1) = C(n+j, n)*(n+j+1)
   (the H instance at k := n+j, r := n) *)
Lemma zb2_ga_bkC_step : forall n j : nat,
  Id ((bkC (n + Datatypes.S j) n * Datatypes.S j)%nat)
     ((bkC (n + j) n * (n + Datatypes.S j))%nat).
Proof.
  intros n j.
  destruct (zb2_ga_bkC_HG (n + j)%nat) as [IHh _].
  assert (Hle : (n <= n + j)%nat) by lia.
  apply RealSetoid.eq_Id.
  replace (n + Datatypes.S j)%nat with (Datatypes.S (n + j))%nat by lia.
  pose proof (RealSetoid.Id_eq _ _ (IHh n Hle)) as HH.
  replace (Datatypes.S (n + j) - n)%nat with (Datatypes.S j)%nat in HH by lia.
  exact HH.
Defined.

(* ===================================================================== *)
(* Section 2: the exact ratio law of zb2_term (cross-multiplied form)     *)
(* ===================================================================== *)

(* Side-condition disposal for the field tactic: every denominator atom is
   a positive q_fact, a positive (S k)#1, or a product of two positives;
   positivity is read on the Set-layer faces and converted to the Prop
   order face only inside this proof-body tactic. *)
Ltac zb2_ga_nonzero :=
  repeat split;
  first [ apply Qnot_eq_sym; apply Qlt_not_eq; apply QltT_to_Qlt; apply q_fact_pos
        | apply Qnot_eq_sym; apply Qlt_not_eq; apply QltT_to_Qlt;
            apply zb2_ga_natpos_lt; lia
        | apply Qnot_eq_sym; apply Qlt_not_eq; apply Qmult_lt_0_compat;
            [ apply QltT_to_Qlt; apply q_fact_pos
            | apply QltT_to_Qlt; apply zb2_ga_natpos_lt; lia ]
        | apply Qnot_eq_sym; apply Qlt_not_eq; apply Qmult_lt_0_compat;
            [ apply QltT_to_Qlt; apply zb2_ga_natpos_lt; lia
            | apply QltT_to_Qlt; apply q_fact_pos ]
        | apply Qnot_eq_sym; apply Qlt_not_eq; apply Qmult_lt_0_compat;
            [ apply QltT_to_Qlt; apply zb2_ga_natpos_lt; lia
            | apply QltT_to_Qlt; apply zb2_ga_natpos_lt; lia ] ].

(* Ratio law: a(n,j+1)*(j+1)*(2n+j+2)^2 = a(n,j)*(n+j+1)^3, i.e.
   r_j = a(n,j+1)/a(n,j) = (n+j+1)^3 / ((j+1)(2n+j+2)^2) in division-free
   form.  Built by unfolding zb2_term, the successor law of q_fact, and
   the binomial multiplication step, then closing both legs with field. *)
Lemma zb2_ga_term_ratio : forall n j : nat,
  QeqT (zb2_term n (Datatypes.S j)
        * ((Z.of_nat (Datatypes.S j) # 1)
           * (Z.of_nat (n + Datatypes.S j + n + 1) # 1)
           * (Z.of_nat (n + Datatypes.S j + n + 1) # 1)))
       (zb2_term n j
        * ((Z.of_nat (n + Datatypes.S j) # 1)
           * (Z.of_nat (n + Datatypes.S j) # 1)
           * (Z.of_nat (n + Datatypes.S j) # 1))).
Proof.
  intros n j. apply qeq_imp_qeqT. unfold zb2_term.
  replace (n + Datatypes.S j + n + 1)%nat with (Datatypes.S (n + j + n + 1)) by lia.
  replace (n + Datatypes.S j)%nat with (Datatypes.S (n + j)) by lia.
  rewrite (qeqT_imp_qeq _ _ (q_fact_succ (n + j))).
  rewrite (qeqT_imp_qeq _ _ (q_fact_succ (n + j + n + 1))).
  pose proof (RealSetoid.Id_eq _ _ (zb2_ga_bkC_step n j)) as Hs.
  replace (n + Datatypes.S j)%nat with (Datatypes.S (n + j)) in Hs by lia.
  assert (HbkQ : (Z.of_nat (bkC (Datatypes.S (n + j)) n) # 1)
                 * (Z.of_nat (Datatypes.S j) # 1)
              == (Z.of_nat (bkC (n + j) n) # 1)
                 * (Z.of_nat (Datatypes.S (n + j)) # 1)).
  { assert (Hz : (Z.of_nat (bkC (Datatypes.S (n + j)) n) * Z.of_nat (Datatypes.S j)
               = Z.of_nat (bkC (n + j) n) * Z.of_nat (Datatypes.S (n + j)))%Z).
    { rewrite <- !Nat2Z.inj_mul. f_equal. exact Hs. }
    unfold Qeq. cbn [Qnum Qden Qmult]. rewrite Hz. lia. }
  transitivity ((Z.of_nat (bkC (Datatypes.S (n + j)) n) # 1)
                * (Z.of_nat (Datatypes.S j) # 1)
                * ((Z.of_nat (Datatypes.S (n + j)) # 1)
                   * (Z.of_nat (Datatypes.S (n + j)) # 1))
                * (q_fact (n + j) * q_fact n / q_fact (n + j + n + 1))
                * (q_fact (n + j) * q_fact n / q_fact (n + j + n + 1))).
  { field; zb2_ga_nonzero. }
  rewrite HbkQ.
  field; zb2_ga_nonzero.
Defined.

(* ===================================================================== *)
(* Section 3: the two-factor inequalities                                *)
(* ===================================================================== *)

(* Factor A (unconditional): (n+j+1)(j+3) <= (j+2)(2n+j+2);
   the difference n*j + n + j + 1 = (n+1)(j+1) is positive everywhere *)
Lemma zb2_ga_A_le : forall n j : nat,
  QleT' ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1))
        ((Z.of_nat (j + 2) # 1) * (Z.of_nat (2 * n + j + 2) # 1)).
Proof.
  intros n j. apply Qle_to_QleT'. unfold Qle. cbn [Qnum Qden Qmult Pos.mul]. nia.
Defined.

(* Factor B (threshold form): n^2 <= j+1 implies (n+j+1)^2 <= (j+1)(2n+j+2);
   the difference j+1-n^2 is nonnegative exactly inside the threshold *)
Lemma zb2_ga_B_le : forall n j : nat, (n * n <= Datatypes.S j)%nat ->
  QleT' ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1))
        ((Z.of_nat (j + 1) # 1) * (Z.of_nat (2 * n + j + 2) # 1)).
Proof.
  intros n j Hsq. apply Qle_to_QleT'. unfold Qle. cbn [Qnum Qden Qmult Pos.mul]. nia.
Defined.

(* Composition of the two factors: inside the threshold the numerator
   N = (n+j+1)^3 times (j+3) is at most (j+2) times the denominator
   D = (j+1)(2n+j+2)^2 *)
Lemma zb2_ga_ND_le : forall n j : nat,
  (1 <= n)%nat -> (2 <= j)%nat -> (n * n <= Datatypes.S j)%nat ->
  QleT' ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1)
         * (Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1))
        ((Z.of_nat (j + 2) # 1)
         * ((Z.of_nat (Datatypes.S j) # 1)
            * (Z.of_nat (2 * n + j + 2) # 1)
            * (Z.of_nat (2 * n + j + 2) # 1))).
Proof.
  intros n j Hn Hj Hsq. apply Qle_to_QleT'.
  pose proof (zb2_ga_B_le n j Hsq) as HB.
  replace (j + 1)%nat with (Datatypes.S j)%nat in HB by lia.
  assert (Ha0T : QleT' 0 ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1))).
  { apply Qle_to_QleT'. apply Qmult_le_0_compat.
    - exact (QleT'_to_Qle _ _ (zb2_ga_natpos_ge (n + j + 1))).
    - exact (QleT'_to_Qle _ _ (zb2_ga_natpos_ge (j + 3))). }
  assert (Hc0T : QleT' 0 ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1))).
  { apply Qle_to_QleT'. apply Qmult_le_0_compat.
    - exact (QleT'_to_Qle _ _ (zb2_ga_natpos_ge (n + j + 1))).
    - exact (QleT'_to_Qle _ _ (zb2_ga_natpos_ge (n + j + 1))). }
  assert (E1 : ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1)
                * (Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1))
             == ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1))
                * ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1)))
    by ring.
  rewrite E1.
  apply (Qle_trans
           (((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1))
            * ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1)))
           (((Z.of_nat (j + 2) # 1) * (Z.of_nat (2 * n + j + 2) # 1))
            * ((Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (2 * n + j + 2) # 1)))).
  - exact (QleT'_to_Qle _ _
             (zb2_ga_mult_le _ _ _ _ Ha0T Hc0T (zb2_ga_A_le n j) HB)).
  - assert (E : ((Z.of_nat (j + 2) # 1) * (Z.of_nat (2 * n + j + 2) # 1))
                * ((Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (2 * n + j + 2) # 1))
             == (Z.of_nat (j + 2) # 1)
                * ((Z.of_nat (Datatypes.S j) # 1)
                   * (Z.of_nat (2 * n + j + 2) # 1)
                   * (Z.of_nat (2 * n + j + 2) # 1)))
      by ring.
    rewrite E. apply Qle_refl.
Defined.

(* ===================================================================== *)
(* Section 4: per-step decay and monotonicity beyond the threshold        *)
(* ===================================================================== *)

(* Rational value of a nat successor: (S k)#1 == 1 + (k)#1 *)
Lemma zb2_ga_qsucc : forall k : nat,
  QeqT (Z.of_nat (Datatypes.S k) # 1) (1 + (Z.of_nat k # 1)).
Proof.
  intro k. apply qeq_imp_qeqT. unfold Qeq, Qplus. cbn [Qnum Qden].
  rewrite Nat2Z.inj_succ. lia.
Defined.

(* Per-step decay (crossed form): inside the threshold,
   a(n,j+1)*(j+3) <= a(n,j)*(j+2).  The ratio law rescales the left side
   to a(n,j)*N*(j+3), the composed factor inequality gives N*(j+3) <=
   (j+2)*D, and the positive factor D cancels. *)
Theorem zb2_ga_term_step_le : forall n j : nat,
  (1 <= n)%nat -> (2 <= j)%nat -> (n * n <= Datatypes.S j)%nat ->
  QleT' (zb2_term n (Datatypes.S j) * (Z.of_nat (j + 3) # 1))
        (zb2_term n j * (Z.of_nat (j + 2) # 1)).
Proof.
  intros n j Hn Hj Hsq.
  assert (Hj1 : (1 <= Datatypes.S j)%nat) by lia.
  assert (Hd2 : (1 <= 2 * n + j + 2)%nat) by lia.
  pose proof (QltT_to_Qlt _ _ (zb2_ga_natpos_lt (Datatypes.S j) Hj1)) as Hj1p.
  pose proof (QltT_to_Qlt _ _ (zb2_ga_natpos_lt (2 * n + j + 2) Hd2)) as Hd2p.
  assert (HD : 0 < (Z.of_nat (Datatypes.S j) # 1)
                   * (Z.of_nat (2 * n + j + 2) # 1)
                   * (Z.of_nat (2 * n + j + 2) # 1)).
  { apply Qmult_lt_0_compat.
    - apply Qmult_lt_0_compat; assumption.
    - exact Hd2p. }
  pose proof (qeqT_imp_qeq _ _ (zb2_ga_term_ratio n j)) as Hr.
  replace (n + Datatypes.S j + n + 1)%nat with (2 * n + j + 2)%nat in Hr by lia.
  replace (n + Datatypes.S j)%nat with (n + j + 1)%nat in Hr by lia.
  pose proof (zb2_ga_ND_le n j Hn Hj Hsq) as HN.
  apply (zb2_ga_cancel_r _ _
           ((Z.of_nat (Datatypes.S j) # 1)
            * (Z.of_nat (2 * n + j + 2) # 1)
            * (Z.of_nat (2 * n + j + 2) # 1))).
  - apply Qlt_to_QltT. exact HD.
  - apply Qle_to_QleT'.
    assert (E1 : (zb2_term n (Datatypes.S j) * (Z.of_nat (j + 3) # 1))
                 * ((Z.of_nat (Datatypes.S j) # 1)
                    * (Z.of_nat (2 * n + j + 2) # 1)
                    * (Z.of_nat (2 * n + j + 2) # 1))
              == (zb2_term n (Datatypes.S j)
                  * ((Z.of_nat (Datatypes.S j) # 1)
                     * (Z.of_nat (2 * n + j + 2) # 1)
                     * (Z.of_nat (2 * n + j + 2) # 1)))
                 * (Z.of_nat (j + 3) # 1))
      by ring.
    rewrite E1. rewrite Hr.
    assert (E2 : (zb2_term n j
                  * ((Z.of_nat (n + j + 1) # 1)
                     * (Z.of_nat (n + j + 1) # 1)
                     * (Z.of_nat (n + j + 1) # 1)))
                 * (Z.of_nat (j + 3) # 1)
              == zb2_term n j
                 * ((Z.of_nat (n + j + 1) # 1)
                    * (Z.of_nat (n + j + 1) # 1)
                    * (Z.of_nat (n + j + 1) # 1)
                    * (Z.of_nat (j + 3) # 1)))
      by ring.
    rewrite E2.
    assert (HE : (zb2_term n j * (Z.of_nat (j + 2) # 1))
                 * ((Z.of_nat (Datatypes.S j) # 1)
                    * (Z.of_nat (2 * n + j + 2) # 1)
                    * (Z.of_nat (2 * n + j + 2) # 1))
              == zb2_term n j
                 * ((Z.of_nat (j + 2) # 1)
                    * ((Z.of_nat (Datatypes.S j) # 1)
                       * (Z.of_nat (2 * n + j + 2) # 1)
                       * (Z.of_nat (2 * n + j + 2) # 1))))
      by ring.
    rewrite HE.
    assert (HN0 : QleT' 0 ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1)
                           * (Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1))).
    { apply Qle_to_QleT'. apply Qmult_le_0_compat.
      - apply Qmult_le_0_compat.
        + apply Qmult_le_0_compat.
          * apply QleT'_to_Qle. apply (zb2_ga_natpos_ge (n + j + 1)).
          * apply QleT'_to_Qle. apply (zb2_ga_natpos_ge (n + j + 1)).
        + apply QleT'_to_Qle. apply (zb2_ga_natpos_ge (n + j + 1)).
      - apply QleT'_to_Qle. apply (zb2_ga_natpos_ge (j + 3)). }
    exact (QleT'_to_Qle _ _
             (zb2_ga_mult_le (zb2_term n j) (zb2_term n j)
                ((Z.of_nat (n + j + 1) # 1) * (Z.of_nat (n + j + 1) # 1)
                 * (Z.of_nat (n + j + 1) # 1) * (Z.of_nat (j + 3) # 1))
                ((Z.of_nat (j + 2) # 1)
                 * ((Z.of_nat (Datatypes.S j) # 1)
                    * (Z.of_nat (2 * n + j + 2) # 1)
                    * (Z.of_nat (2 * n + j + 2) # 1)))
                (qltT_leT' _ _ (zb2_term_pos n j)) HN0
                (Qle_to_QleT' _ _ (Qle_refl (zb2_term n j))) HN)).
Defined.

(* Monotonicity: inside the threshold, a(n,j+1) <= a(n,j).  The decay
   form gives a(n,j+1)*(j+2) <= a(n,j)*(j+2) <= a(n,j)*(j+3) and the
   positive (j+3) cancels. *)
Theorem zb2_ga_term_mono_from : forall n j : nat,
  (1 <= n)%nat -> (2 <= j)%nat -> (n * n <= Datatypes.S j)%nat ->
  QleT' (zb2_term n (Datatypes.S j)) (zb2_term n j).
Proof.
  intros n j Hn Hj Hsq.
  apply (zb2_ga_cancel_r _ _ (Z.of_nat (j + 3) # 1)).
  - apply (zb2_ga_natpos_lt (j + 3)). lia.
  - apply Qle_to_QleT'.
    assert (Hj2 : Qle (Z.of_nat (j + 2) # 1) (Z.of_nat (j + 3) # 1))
      by (unfold Qle; cbn [Qnum Qden]; lia).
    pose proof (QltT_to_Qlt _ _ (zb2_term_pos n j)) as Htp.
    assert (Htp0 : 0 <= zb2_term n j) by (apply (Qlt_le_weak 0); exact Htp).
    assert (HEa : zb2_term n j * (Z.of_nat (j + 2) # 1)
               == (Z.of_nat (j + 2) # 1) * zb2_term n j) by ring.
    assert (HEb : zb2_term n j * (Z.of_nat (j + 3) # 1)
               == (Z.of_nat (j + 3) # 1) * zb2_term n j) by ring.
    apply (Qle_trans _ ((Z.of_nat (j + 2) # 1) * zb2_term n j)).
    + rewrite <- HEa. exact (QleT'_to_Qle _ _ (zb2_ga_term_step_le n j Hn Hj Hsq)).
    + rewrite HEb. exact (Qmult_le_compat_r (Z.of_nat (j + 2) # 1)
                                (Z.of_nat (j + 3) # 1) (zb2_term n j) Hj2 Htp0).
Defined.

(* Shifted monotonicity: inside the threshold at J,
   a(n, J+d+1) <= a(n, J) (induction on the shift d) *)
Theorem zb2_ga_term_drop : forall n d J : nat,
  (1 <= n)%nat -> (2 <= J)%nat -> (n * n <= Datatypes.S J)%nat ->
  QleT' (zb2_term n (Datatypes.S (J + d))) (zb2_term n J).
Proof.
  intros n d J Hn HJ2 Hsq. induction d as [| d IH].
  - replace (J + 0)%nat with J by lia.
    exact (zb2_ga_term_mono_from n J Hn HJ2 Hsq).
  - replace (J + Datatypes.S d)%nat with (Datatypes.S (J + d)) by lia.
    apply (qleT'_trans _ (zb2_term n (Datatypes.S (J + d)))).
    + apply (zb2_ga_term_mono_from n (Datatypes.S (J + d)));
        [ exact Hn | lia | lia ].
    + exact IH.
Defined.

(* ===================================================================== *)
(* Section 5: the theta=1 tail machine and its interface instance         *)
(* ===================================================================== *)

(* Tail machine: starting inside the threshold J, every partial sum with
   M >= J is capped by the explicit rational expression
   I(n,J) + (M-J)*a(n,J).  Induction on M: the step absorbs the new term
   through the shifted monotonicity a(n, S M) <= a(n, J). *)
Theorem zb2_ga_Isum_tail_bound : forall n J M : nat,
  (J <= M)%nat -> (2 <= J)%nat -> (1 <= n)%nat -> (n * n <= Datatypes.S J)%nat ->
  QleT' (zb2_Isum n M)
        (zb2_Isum n J + (Z.of_nat (M - J) # 1) * zb2_term n J).
Proof.
  intros n J M HJM HJ2 Hn Hsq. apply Qle_to_QleT'.
  revert HJM. induction M as [| M IH]; intro HJM.
  - exfalso. lia.
  - destruct (Nat.eq_dec J (Datatypes.S M)) as [Heq | Hne].
    + subst J.
      assert (E : (Z.of_nat (Datatypes.S M - Datatypes.S M) # 1)
                  * zb2_term n (Datatypes.S M) == 0).
      { replace (Datatypes.S M - Datatypes.S M)%nat with 0%nat by lia.
        cbn [Z.of_nat]. ring. }
      rewrite E. rewrite Qplus_0_r. apply Qle_refl.
    + assert (HJM' : (J <= M)%nat) by lia.
      pose proof (IH HJM') as IHq.
      pose proof (QleT'_to_Qle _ _ (zb2_ga_term_drop n (M - J) J Hn HJ2 Hsq)) as Hdrop.
      replace (Datatypes.S (J + (M - J))) with (Datatypes.S M) in Hdrop by lia.
      cbn [zb2_Isum].
      assert (Hmul : (Z.of_nat (M - J) # 1) * zb2_term n J + zb2_term n J
                  == (Z.of_nat (Datatypes.S M - J) # 1) * zb2_term n J).
      { replace (Datatypes.S M - J)%nat with (Datatypes.S (M - J))%nat by lia.
        rewrite (qeqT_imp_qeq _ _ (zb2_ga_qsucc (M - J))). ring. }
      apply (Qle_trans _ (zb2_Isum n J
                          + (Z.of_nat (M - J) # 1) * zb2_term n J
                          + zb2_term n (Datatypes.S M))).
      * exact (Qplus_le_compat _ _ _ _ IHq (Qle_refl _)).
      * rewrite <- Hmul.
        rewrite <- Qplus_assoc.
        exact (Qplus_le_compat _ _ _ _ (Qle_refl _)
                 (Qplus_le_compat _ _ _ _ (Qle_refl _) Hdrop)).
Defined.

(* Interface instance at the sep_small coordinates: n = m+1,
   J = m^2+2m (so the threshold reads J+1 = (m+1)^2 exactly): for M >= J
   the partial sum I(m+1,M) is capped by I(m+1,J) + (M-J)*a(m+1,J). *)
Theorem zb2_ga_tail_at_sm : forall m M : nat,
  (8 <= m)%nat -> (m * m + 2 * m <= M)%nat ->
  QleT' (zb2_Isum (Datatypes.S m) M)
        (zb2_Isum (Datatypes.S m) (m * m + 2 * m)
         + (Z.of_nat (M - (m * m + 2 * m)) # 1)
           * zb2_term (Datatypes.S m) (m * m + 2 * m)).
Proof.
  intros m M Hm HM.
  apply (zb2_ga_Isum_tail_bound (Datatypes.S m) (m * m + 2 * m) M).
  - lia.
  - lia.
  - lia.
  - nia.
Defined.

(* ===================================================================== *)
(* Closing section: assumption audit, one line per statement              *)
(* ===================================================================== *)

Print Assumptions zb2_ga_natpos_lt.
Print Assumptions zb2_ga_natpos_ge.
Print Assumptions zb2_ga_cancel_r.
Print Assumptions zb2_ga_mult_le.
Print Assumptions zb2_ga_bkC_pascal.
Print Assumptions zb2_ga_bkC_edge.
Print Assumptions zb2_ga_bkC_HG.
Print Assumptions zb2_ga_bkC_step.
Print Assumptions zb2_ga_term_ratio.
Print Assumptions zb2_ga_A_le.
Print Assumptions zb2_ga_B_le.
Print Assumptions zb2_ga_ND_le.
Print Assumptions zb2_ga_qsucc.
Print Assumptions zb2_ga_term_step_le.
Print Assumptions zb2_ga_term_mono_from.
Print Assumptions zb2_ga_term_drop.
Print Assumptions zb2_ga_Isum_tail_bound.
Print Assumptions zb2_ga_tail_at_sm.
