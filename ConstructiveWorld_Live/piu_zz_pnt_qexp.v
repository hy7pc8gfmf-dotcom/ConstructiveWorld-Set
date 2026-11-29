(* ========================================================================== *)
(* Module   : piu_zz_pnt_qexp                                                 *)
(* Mission. Q-exponential certificate machinery for the effective-PNT         *)
(*   consumption chain, on decidable Set faces. (i) The Taylor partial sums   *)
(*   of the exponential (reused from S03_QExp) are monotone in the            *)
(*   truncation order for nonnegative arguments; (ii) Taylor remainder upper  *)
(*   bound: for 0 <= x < n + 2 and 2 <= n, exp_partial (n + J) x <=           *)
(*   exp_partial n x * (n+2)/((n+2) - x), the tail beyond level n being       *)
(*   majorized by the geometric series of ratio x/(n+2), the last step using  *)
(*   x <= n*(n+1); (iii) the numeric anchor exp_partial 40 (20) < 664000000,  *)
(*   fixing eps0 = 1/6600 (ln 664000000 >= 20 since e^20 < 664000000, and     *)
(*   20^3 = 8000 >= 6600).                                                    *)
(* Dependencies. S03_QExp (exp_partial, q_pow, q_fact, q_pow_fact_nonneg),    *)
(*   S02_CauchyComplete (QleT'/QeqT/QltT reflection faces with two-way Prop   *)
(*   bridges), piu_zz_padic_clearing (BidT), piu_zz_poincare_engine           *)
(*   (BoolTrueT); Stdlib QArith/ZArith/Arith/Bool/Lia/Extraction.             *)
(* References. the two-sided effective theta bound input slot, section 4:     *)
(*   the integer certificates bracketing e^{(1 -+ eps0) M} consume (i) the    *)
(*   partial-sum monotone family on the lower side and (ii) the Taylor        *)
(*   remainder upper bound on the upper side.                                 *)
(* Constructivity. every statement face is a decidable Set carrier: QleT'/    *)
(*   QeqT/QltT (S02 reflection forms), the disequality carrier QneqB :=       *)
(*   BoolTrueT (negb (Qeq_bool a b)) for nonvanishing premises, BoolTrueT     *)
(*   (Nat.leb k n) for natural-order premises, BidT for the numeric pin;      *)
(*   proofs replay constructive Prop derivations behind the carrier bridges   *)
(*   and close with Qed as pure proof bridges (no classical logic, no admits, *)
(*   no axioms); definitions are transparent; vm_compute only on numeric pins.*)
(* Build. rocq c -native-compiler no -q -Q <live tree root> ""                *)
(*   piu_zz_pnt_qexp.v                                                        *)
(* ========================================================================== *)

From Stdlib Require Import QArith.QArith ZArith.ZArith Arith.Arith Bool.Bool Lia.
Require Import piu_zz_poincare_engine.
Require Import piu_zz_padic_clearing.
Require Import S03_QExp.
Require Import S02_CauchyComplete.

Local Open Scope Q_scope.

(* ============================================================ *)
(* Section 1. Partial-sum monotonicity                          *)
(* ============================================================ *)

(* For x >= 0 the Taylor partial sums of the exponential are monotone in
   the truncation order: each refinement appends the nonnegative term
   x^(S n) / (S n)!.  This monotone family is the lower-side certificate
   machine: every partial sum is a computable rational under-estimate of
   e^x. *)
Lemma zz_qle_add_r0 : forall a t : Q, QleT' 0 t -> QleT' a (a + t).
Proof.
  intros a t H.
  apply QleT'_to_Qle in H.
  apply Qle_to_QleT'.
  rewrite <- (Qplus_0_r a) at 1.
  apply (proj2 (Qplus_le_r 0 t a)). exact H.
Qed.

Theorem zz_qexp_partial_mono : forall (x : Q) (n : nat),
  QleT' (Qmake 0 1) x ->
  QleT' (exp_partial n x) (exp_partial (S n) x).
Proof.
  intros x n Hx0.
  pose proof (q_pow_fact_nonneg x (S n) Hx0) as HT.
  apply Qle_to_QleT'. cbn [exp_partial].
  apply QleT'_to_Qle. apply zz_qle_add_r0. exact HT.
Qed.

(* ============================================================ *)
(* Section 2. Taylor remainder upper bound                      *)
(* ============================================================ *)

(* Upper-side certificate machine: with r = x/(n+2) and 2 <= n, the
   partial sums beyond level n grow by at most a factor r per level, so
   the tail beyond n is majorized by the geometric series
   t_{n+1} * (1 + r + ... + r^{J-1}), and the geometric sum is bounded
   by (n+2)/((n+2) - x). The last-step inequality uses the side bound
   x <= n * (n+1), which follows from x < n + 2 <= n * (n+1) for n >= 2.
   The premise (2 <= n) is necessary: for n <= 1 the ratio bound
   x < n + 2 does not force the per-level decay, and the statement
   fails (e.g. n = 0, x = 1, J = 2). *)

(* Disequality carrier: a <> b (rational disequality) carried as the
   boolean identity negb (Qeq_bool a b) = true; decidable by computation. *)
Definition QneqB (a b : Q) : Set := BoolTrueT (negb (Qeq_bool a b)).

Lemma zz_qle_add : forall a b c d : Q,
  QleT' a b -> QleT' c d -> QleT' (a + c) (b + d).
Proof.
  intros a b c d Hab Hcd.
  apply QleT'_to_Qle in Hab. apply QleT'_to_Qle in Hcd.
  apply Qle_to_QleT'.
  apply (Qle_trans _ (a + d)).
  - apply (proj2 (Qplus_le_r c d a)). exact Hcd.
  - apply (proj2 (Qplus_le_l a b d)). exact Hab.
Qed.

Lemma zz_qmult_inv_l : forall a : Q, QneqB a 0 -> QeqT (/a * a) 1.
Proof.
  intros a Ha.
  unfold QneqB in Ha. destruct Ha as [Ha].
  apply negb_true_iff in Ha. apply Qeq_bool_neq in Ha.
  apply qeq_imp_qeqT.
  rewrite (Qmult_comm (/a) a). apply Qmult_inv_r. exact Ha.
Qed.

Definition zz_qterm (x : Q) (k : nat) : Q := q_pow x k / q_fact k.

Fixpoint qpown (r : Q) (j : nat) : Q :=
  match j with
  | O => 1
  | S j' => qpown r j' * r
  end.

Fixpoint zz_qgeom (r : Q) (J : nat) : Q :=
  match J with
  | O => 0
  | S J' => zz_qgeom r J' + qpown r J'
  end.

Lemma zz_qmul_neq0 : forall a b : Q, QneqB a 0 -> QneqB b 0 -> QneqB (a * b) 0.
Proof.
  intros a b Ha Hb.
  destruct Hb as [Hb]. apply negb_true_iff in Hb. apply Qeq_bool_neq in Hb.
  apply boolTrueT_intro.
  destruct (Qeq_bool (a * b) 0) eqn:Heq.
  - apply Qeq_bool_eq in Heq. exfalso. apply Hb.
    assert (Hid : b == /a * (a * b)).
    { rewrite (Qmult_assoc (/a) a b).
      rewrite (qeqT_imp_qeq _ _ (zz_qmult_inv_l a Ha)).
      symmetry. apply Qmult_1_l. }
    rewrite Hid, Heq, Qmult_0_r. reflexivity.
  - reflexivity.
Qed.

Lemma zz_qfact_pos : forall k : nat, QltT 0 (q_fact k).
Proof.
  intro k. apply Qlt_to_QltT.
  induction k as [|k IH].
  - cbn [q_fact]. unfold Qlt, Qnum, Qden. cbn. lia.
  - cbn [q_fact]. apply Qmult_lt_0_compat.
    + unfold Qlt, Qnum, Qden. cbn. lia.
    + exact IH.
Qed.

Lemma zz_qfact_neq0 : forall k : nat, QneqB (q_fact k) 0.
Proof.
  intro k. induction k as [|k IH].
  - apply boolTrueT_intro. vm_compute. reflexivity.
  - cbn [q_fact]. apply zz_qmul_neq0.
    + apply boolTrueT_intro.
      destruct (Qeq_bool ((Z.of_nat (S k)) # 1) 0) eqn:E.
      * apply Qeq_bool_eq in E. exfalso.
        assert (Hp : (0 < Z.of_nat (S k))%Z) by lia.
        unfold Qeq, Qnum, Qden in E. cbn in E. lia.
      * reflexivity.
    + exact IH.
Qed.

Lemma zz_qle0_add : forall a b : Q, QleT' 0 a -> QleT' 0 b -> QleT' 0 (a + b).
Proof.
  intros a b Ha Hb.
  apply QleT'_to_Qle in Ha. apply QleT'_to_Qle in Hb.
  apply Qle_to_QleT'.
  assert (E : a + 0 == a) by ring.
  apply (Qle_trans _ (a + 0)).
  - rewrite E. exact Ha.
  - apply (proj2 (Qplus_le_r 0 b a)). exact Hb.
Qed.

Lemma zz_qexp_ge_0 : forall (x : Q) (m : nat),
  QleT' 0 x -> QleT' 0 (exp_partial m x).
Proof.
  intros x m Hx. apply Qle_to_QleT'.
  induction m as [|m IH].
  - cbn [exp_partial]. unfold Qle. cbn. lia.
  - cbn [exp_partial]. apply QleT'_to_Qle. apply zz_qle0_add.
    + apply Qle_to_QleT'. exact IH.
    + apply q_pow_fact_nonneg. exact Hx.
Qed.

Lemma zz_qle_add_l0 : forall t a : Q, QleT' 0 t -> QleT' a (t + a).
Proof.
  intros t a H.
  apply QleT'_to_Qle in H. apply Qle_to_QleT'.
  rewrite Qplus_comm.
  apply QleT'_to_Qle. apply zz_qle_add_r0.
  apply Qle_to_QleT'. exact H.
Qed.

Lemma zz_qterm_0 : forall x : Q, QeqT (zz_qterm x 0) 1.
Proof.
  intro x. apply qeq_imp_qeqT.
  unfold zz_qterm. cbn [q_pow q_fact]. reflexivity.
Qed.

Lemma zz_qterm_S_mul : forall (x : Q) (k : nat),
  QeqT (zz_qterm x (S k)) (zz_qterm x k * (x / ((Z.of_nat k + 1) # 1))).
Proof.
  intros x k. apply qeq_imp_qeqT.
  unfold zz_qterm. cbn [q_pow q_fact].
  rewrite Nat2Z.inj_succ.
  change (Z.succ (Z.of_nat k)) with (Z.of_nat k + 1)%Z.
  unfold Qdiv. rewrite Qinv_mult_distr. ring.
Qed.

Lemma zz_qterm_pos : forall (x : Q) (k : nat),
  QleT' 0 x -> QleT' 0 (zz_qterm x k).
Proof.
  intros x k Hx. unfold zz_qterm. apply q_pow_fact_nonneg. exact Hx.
Qed.

Lemma zz_qexp_ge_last : forall (x : Q) (m : nat),
  QleT' 0 x -> QleT' (zz_qterm x m) (exp_partial m x).
Proof.
  intros x m Hx. apply Qle_to_QleT'.
  induction m as [|m IH].
  - rewrite (qeqT_imp_qeq _ _ (zz_qterm_0 x)).
    cbn [exp_partial]. apply Qle_refl.
  - cbn [exp_partial]. unfold zz_qterm.
    apply QleT'_to_Qle. apply zz_qle_add_l0.
    apply zz_qexp_ge_0. exact Hx.
Qed.

Lemma zz_qexp_ge_two_terms : forall (x : Q) (n : nat),
  QleT' 0 x -> BoolTrueT (Nat.leb 1 n) ->
  QleT' (zz_qterm x (n - 1) + zz_qterm x n) (exp_partial n x).
Proof.
  intros x n Hx Hn.
  destruct Hn as [Hn]. apply (proj1 (Nat.leb_le 1 n)) in Hn.
  apply Qle_to_QleT'.
  destruct n as [|m]; [lia |].
  cbn [exp_partial].
  replace (S m - 1)%nat with m by lia.
  unfold zz_qterm.
  apply QleT'_to_Qle. apply zz_qle_add.
  - apply zz_qexp_ge_last. exact Hx.
  - apply qleT'_refl.
Qed.

Lemma zz_qpown_pos : forall (r : Q) (j : nat), QleT' 0 r -> QleT' 0 (qpown r j).
Proof.
  intros r j Hr. apply QleT'_to_Qle in Hr. apply Qle_to_QleT'.
  induction j as [|j IH].
  - cbn [qpown]. unfold Qle. cbn. lia.
  - cbn [qpown]. apply Qmult_le_0_compat; assumption.
Qed.

Lemma zz_qgeom_mult : forall (r : Q) (J : nat),
  QeqT ((1 - r) * zz_qgeom r J) (1 - qpown r J).
Proof.
  intros r J. apply qeq_imp_qeqT.
  induction J as [|J IH].
  - cbn [zz_qgeom qpown]. ring.
  - cbn [zz_qgeom qpown].
    rewrite (Qmult_comm (1 - r) (zz_qgeom r J + qpown r J)).
    rewrite (Qmult_plus_distr_l (zz_qgeom r J) (qpown r J) (1 - r)).
    rewrite (Qmult_comm (zz_qgeom r J) (1 - r)).
    rewrite IH. ring.
Qed.

Lemma zz_qdiv_le : forall (x a b : Q),
  QleT' 0 x -> QltT 0 a -> QleT' a b -> QleT' (x / b) (x / a).
Proof.
  intros x a b Hx Ha Hab.
  apply QleT'_to_Qle in Hx. apply QltT_to_Qlt in Ha. apply QleT'_to_Qle in Hab.
  apply Qle_to_QleT'.
  unfold Qdiv.
  apply (Qle_trans _ ((/b) * x)).
  - rewrite (Qmult_comm x (/b)). apply Qle_refl.
  - rewrite (Qmult_comm x (/a)). apply Qmult_le_compat_r; [| exact Hx].
    destruct (Qlt_le_dec a b) as [Hlt | Heq].
    + apply (Qlt_le_weak (/b) (/a)).
      apply (proj1 (Qinv_lt_contravar a b Ha
                      ltac:(apply (Qlt_trans 0 a b); [exact Ha | exact Hlt]))).
      exact Hlt.
    + rewrite (Qle_antisym a b Hab Heq). apply Qle_refl.
Qed.

Lemma zz_qdiv_pos : forall (x a : Q),
  QleT' 0 x -> QltT 0 a -> QleT' 0 (x / a).
Proof.
  intros x a Hx Ha.
  apply QleT'_to_Qle in Hx. apply QltT_to_Qlt in Ha.
  apply Qle_to_QleT'.
  unfold Qdiv. apply Qmult_le_0_compat.
  - exact Hx.
  - apply Qinv_le_0_compat. apply (Qlt_le_weak 0). exact Ha.
Qed.

Lemma zz_qpow_pos : forall (x : Q) (m : nat), QleT' 0 x -> QleT' 0 (q_pow x m).
Proof.
  intros x m Hx. apply QleT'_to_Qle in Hx. apply Qle_to_QleT'.
  induction m as [|m IH].
  - cbn [q_pow]. unfold Qle. cbn. lia.
  - cbn [q_pow]. apply Qmult_le_0_compat; assumption.
Qed.

Lemma zz_qterm_decay : forall (x : Q) (n j : nat),
  QleT' 0 x -> BoolTrueT (Nat.leb 2 n) ->
  QleT' (zz_qterm x (n + 1 + j))
        (zz_qterm x (n + 1) * qpown (x / ((Z.of_nat (n + 2)) # 1)) j).
Proof.
  intros x n j Hx Hn.
  destruct Hn as [Hn]. apply (proj1 (Nat.leb_le 2 n)) in Hn.
  apply Qle_to_QleT'.
  induction j as [|j IH].
  - rewrite Nat.add_0_r.
    cbn [qpown]. unfold zz_qterm. rewrite Qmult_1_r. apply Qle_refl.
  - assert (Hstep : zz_qterm x (n + 1 + S j)
                    == zz_qterm x (n + 1 + j)
                       * (x / ((Z.of_nat (n + 1 + j) + 1) # 1))).
    { replace (n + 1 + S j)%nat with (S (n + 1 + j)) by lia.
      exact (qeqT_imp_qeq _ _ (zz_qterm_S_mul x (n + 1 + j))). }
    rewrite Hstep.
    assert (Hratio : x / ((Z.of_nat (n + 1 + j) + 1) # 1)
                     <= x / ((Z.of_nat (n + 2)) # 1)).
    { apply QleT'_to_Qle. apply zz_qdiv_le.
      - exact Hx.
      - apply Qlt_to_QltT. unfold Qlt, Qnum, Qden; cbn; lia.
      - apply Qle_to_QleT'. unfold Qle, Qnum, Qden; cbn; lia. }
    assert (Hchain : zz_qterm x (n + 1 + j)
                       * (x / ((Z.of_nat (n + 1 + j) + 1) # 1))
                     <= zz_qterm x (n + 1)
                        * qpown (x / ((Z.of_nat (n + 2)) # 1)) (S j)).
    { apply (Qle_trans _ (zz_qterm x (n + 1)
                          * qpown (x / ((Z.of_nat (n + 2)) # 1)) j
                          * (x / ((Z.of_nat (n + 1 + j) + 1) # 1)))).
      - apply Qmult_le_compat_r.
        + exact IH.
        + apply QleT'_to_Qle. apply zz_qdiv_pos.
          * exact Hx.
          * apply Qlt_to_QltT. unfold Qlt, Qnum, Qden; cbn; lia.
      - apply (Qle_trans _ (zz_qterm x (n + 1)
                            * qpown (x / ((Z.of_nat (n + 2)) # 1)) j
                            * (x / ((Z.of_nat (n + 2)) # 1)))).
        + rewrite (Qmult_comm (zz_qterm x (n + 1)
                    * qpown (x / ((Z.of_nat (n + 2)) # 1)) j)
                    (x / ((Z.of_nat (n + 1 + j) + 1) # 1))).
          rewrite (Qmult_comm (zz_qterm x (n + 1)
                      * qpown (x / ((Z.of_nat (n + 2)) # 1)) j)
                      (x / ((Z.of_nat (n + 2)) # 1))).
          apply Qmult_le_compat_r.
          * exact Hratio.
          * apply Qmult_le_0_compat.
            -- unfold zz_qterm. apply QleT'_to_Qle. apply q_pow_fact_nonneg.
               exact Hx.
            -- apply QleT'_to_Qle. apply zz_qpown_pos. apply zz_qdiv_pos.
               ++ exact Hx.
               ++ apply Qlt_to_QltT. unfold Qlt, Qnum, Qden; cbn; lia.
        + assert (Hrssoc : zz_qterm x (n + 1)
                           * qpown (x / ((Z.of_nat (n + 2)) # 1)) j
                           * (x / ((Z.of_nat (n + 2)) # 1))
                           == zz_qterm x (n + 1)
                              * (qpown (x / ((Z.of_nat (n + 2)) # 1)) j
                                 * (x / ((Z.of_nat (n + 2)) # 1)))) by ring.
          rewrite Hrssoc. apply Qle_refl.
    }
    exact Hchain.
Qed.

Lemma zz_qexp_step_bound : forall (x : Q) (n J : nat),
  QleT' 0 x -> BoolTrueT (Nat.leb 2 n) ->
  QleT' (exp_partial (n + J) x)
        (exp_partial n x
         + zz_qterm x (n + 1) * zz_qgeom (x / ((Z.of_nat (n + 2)) # 1)) J).
Proof.
  intros x n J Hx Hn.
  apply Qle_to_QleT'.
  induction J as [|J IH].
  - replace (n + 0)%nat with n by lia. cbn [zz_qgeom].
    apply QleT'_to_Qle. apply zz_qle_add_r0.
    apply Qle_to_QleT'. rewrite Qmult_0_r. apply Qle_refl.
  - assert (Hsplit : exp_partial (n + S J) x
                     == exp_partial (n + J) x + zz_qterm x (S (n + J))).
    { replace (n + S J)%nat with (S (n + J)) by lia.
      cbn [exp_partial]. unfold zz_qterm. reflexivity. }
    rewrite Hsplit.
    replace (S (n + J))%nat with ((n + 1 + J)%nat) by lia.
    cbn [zz_qgeom].
    assert (Hd : zz_qterm x (n + 1)
                 * (zz_qgeom (x / ((Z.of_nat (n + 2)) # 1)) J
                    + qpown (x / ((Z.of_nat (n + 2)) # 1)) J)
                 == zz_qterm x (n + 1) * zz_qgeom (x / ((Z.of_nat (n + 2)) # 1)) J
                    + zz_qterm x (n + 1) * qpown (x / ((Z.of_nat (n + 2)) # 1)) J).
    { rewrite (Qmult_comm (zz_qterm x (n + 1))
                (zz_qgeom (x / ((Z.of_nat (n + 2)) # 1)) J
                 + qpown (x / ((Z.of_nat (n + 2)) # 1)) J)).
      rewrite (Qmult_plus_distr_l (zz_qgeom (x / ((Z.of_nat (n + 2)) # 1)) J)
                                  (qpown (x / ((Z.of_nat (n + 2)) # 1)) J)
                                  (zz_qterm x (n + 1))).
      rewrite (Qmult_comm (zz_qgeom (x / ((Z.of_nat (n + 2)) # 1)) J)
                (zz_qterm x (n + 1))).
      rewrite (Qmult_comm (qpown (x / ((Z.of_nat (n + 2)) # 1)) J)
                (zz_qterm x (n + 1))).
      reflexivity. }
    rewrite Hd.
    apply (Qle_trans _ ((exp_partial n x
                          + zz_qterm x (n + 1)
                          * zz_qgeom (x / ((Z.of_nat (n + 2)) # 1)) J)
                         + zz_qterm x (n + 1 + J))).
    + apply (proj2 (Qplus_le_l (exp_partial (n + J) x)
                  (exp_partial n x
                   + zz_qterm x (n + 1)
                   * zz_qgeom (x / ((Z.of_nat (n + 2)) # 1)) J)
                  (zz_qterm x (n + 1 + J)))).
      exact IH.
    + assert (Hassoc : (exp_partial n x
                        + zz_qterm x (n + 1)
                        * zz_qgeom (x / ((Z.of_nat (n + 2)) # 1)) J)
                       + zz_qterm x (n + 1 + J)
                       == exp_partial n x
                          + (zz_qterm x (n + 1)
                             * zz_qgeom (x / ((Z.of_nat (n + 2)) # 1)) J
                             + zz_qterm x (n + 1 + J))) by ring.
      rewrite Hassoc.
      apply QleT'_to_Qle. apply zz_qle_add; [apply qleT'_refl |].
      apply zz_qle_add;
        [apply qleT'_refl | apply (zz_qterm_decay x n J Hx Hn)].
Qed.

Lemma zz_qmul_div_r : forall (u a : Q),
  QneqB a 0 -> QeqT ((1 - u / a) * a) (a - u).
Proof.
  intros u a Ha.
  apply qeq_imp_qeqT.
  unfold Qdiv.
  assert (Hd : (1 - u * /a) * a == 1 * a - (u * /a) * a) by ring.
  rewrite Hd.
  rewrite <- (Qmult_assoc u (/a) a).
  rewrite (qeqT_imp_qeq _ _ (zz_qmult_inv_l a Ha)).
  ring.
Qed.

Lemma zz_qgeom_tail_le : forall (x : Q) (n J : nat),
  QleT' 0 x -> BoolTrueT (Nat.leb 2 n) ->
  QleT' (zz_qgeom (x / ((Z.of_nat (n + 2)) # 1)) J
         * (((Z.of_nat (n + 2)) # 1) - x))
        (((Z.of_nat (n + 2)) # 1)).
Proof.
  intros x n J Hx Hn.
  apply Qle_to_QleT'.
  assert (Hapos : 0 < ((Z.of_nat (n + 2)) # 1))
    by (unfold Qlt, Qnum, Qden; cbn; lia).
  assert (Hr0 : QleT' 0 (x / ((Z.of_nat (n + 2)) # 1))).
  { apply zz_qdiv_pos. exact Hx. apply Qlt_to_QltT. exact Hapos. }
  assert (HaneB : QneqB ((Z.of_nat (n + 2)) # 1) 0).
  { apply boolTrueT_intro.
    destruct (Qeq_bool ((Z.of_nat (n + 2)) # 1) 0) eqn:E.
    - apply Qeq_bool_eq in E. exfalso.
      unfold Qlt, Qnum, Qden in Hapos. cbn in Hapos.
      unfold Qeq, Qnum, Qden in E. cbn in E. lia.
    - reflexivity. }
  assert (Hshape : ((Z.of_nat (n + 2)) # 1) - x
                   == (1 - x / ((Z.of_nat (n + 2)) # 1))
                      * ((Z.of_nat (n + 2)) # 1)).
  { apply Qeq_sym.
    exact (qeqT_imp_qeq _ _ (zz_qmul_div_r x ((Z.of_nat (n + 2)) # 1) HaneB)). }
  apply (Qle_trans _ ((zz_qgeom (x / ((Z.of_nat (n + 2)) # 1)) J
                       * (1 - x / ((Z.of_nat (n + 2)) # 1)))
                      * ((Z.of_nat (n + 2)) # 1))).
  - assert (Hjoin : zz_qgeom (x / ((Z.of_nat (n + 2)) # 1)) J
                      * (((Z.of_nat (n + 2)) # 1) - x)
                    == (zz_qgeom (x / ((Z.of_nat (n + 2)) # 1)) J
                        * (1 - x / ((Z.of_nat (n + 2)) # 1)))
                       * ((Z.of_nat (n + 2)) # 1)).
    { rewrite Hshape. ring. }
    rewrite Hjoin. apply Qle_refl.
  - apply (Qle_trans _ (1 * ((Z.of_nat (n + 2)) # 1))).
    + apply Qmult_le_compat_r.
      * rewrite (Qmult_comm (zz_qgeom (x / ((Z.of_nat (n + 2)) # 1)) J)
                  (1 - x / ((Z.of_nat (n + 2)) # 1))).
        rewrite (qeqT_imp_qeq _ _
                   (zz_qgeom_mult (x / ((Z.of_nat (n + 2)) # 1)) J)).
        apply (Qle_trans _ ((1 - qpown (x / ((Z.of_nat (n + 2)) # 1)) J)
                            + qpown (x / ((Z.of_nat (n + 2)) # 1)) J)).
        -- apply QleT'_to_Qle. apply zz_qle_add_r0.
           apply zz_qpown_pos. exact Hr0.
        -- assert (Hone : ((1 - qpown (x / ((Z.of_nat (n + 2)) # 1)) J)
                           + qpown (x / ((Z.of_nat (n + 2)) # 1)) J) == 1)
             by ring.
           rewrite Hone. apply Qle_refl.
      * unfold Qle. apply (Qlt_le_weak 0). exact Hapos.
    + rewrite Qmult_1_l. apply Qle_refl.
Qed.

Lemma zz_qdiv_mul_cancel : forall (u v F : Q),
  QneqB F 0 -> QeqT ((u / F) * v * F) (u * v).
Proof.
  intros u v F HF.
  apply qeq_imp_qeqT.
  unfold Qdiv.
  rewrite <- (Qmult_assoc (u * /F) v F).
  rewrite (Qmult_comm v F).
  rewrite (Qmult_assoc (u * /F) F v).
  rewrite <- (Qmult_assoc u (/F) F).
  rewrite (qeqT_imp_qeq _ _ (zz_qmult_inv_l F HF)).
  ring.
Qed.

Lemma zz_qmake_mul : forall a b : Z, QeqT ((a # 1) * (b # 1)) ((a * b) # 1).
Proof. intros a b. apply qeq_imp_qeqT. reflexivity. Qed.

(* A product bounded by D with D > 0 converts to a quotient bound. *)
Lemma zz_qmul_d_le : forall (x W D : Q),
  QltT 0 D -> QleT' (x * D) W -> QleT' x (W / D).
Proof.
  intros x W D HD Hle.
  apply QltT_to_Qlt in HD. apply QleT'_to_Qle in Hle.
  apply Qle_to_QleT'.
  unfold Qdiv.
  assert (HDne : ~ D == 0).
  { intro Hc. rewrite Hc in HD. unfold Qlt in HD. cbn in HD. discriminate. }
  assert (HDneB : QneqB D 0).
  { apply boolTrueT_intro. destruct (Qeq_bool D 0) eqn:E.
    - apply Qeq_bool_eq in E. exfalso. apply HDne. exact E.
    - reflexivity. }
  assert (HDinv : D * /D == 1).
  { rewrite (Qmult_comm D (/D)).
    exact (qeqT_imp_qeq _ _ (zz_qmult_inv_l D HDneB)). }
  apply (Qle_trans _ (x * D * /D)).
  - rewrite <- (Qmult_assoc x D (/D)).
    rewrite HDinv. rewrite Qmult_1_r. apply Qle_refl.
  - apply Qmult_le_compat_r.
    + exact Hle.
    + apply Qinv_le_0_compat. apply (Qlt_le_weak 0). exact HD.
Qed.

Lemma zz_qexp_core_claim : forall (x : Q) (n : nat),
  QleT' 0 x -> QleT' x ((Z.of_nat n * (Z.of_nat n + 1)) # 1) ->
  BoolTrueT (Nat.leb 2 n) ->
  QleT' (zz_qterm x (n + 1) * ((Z.of_nat (n + 2)) # 1))
        (exp_partial n x * x).
Proof.
  intros x n Hx Hzle Hn.
  destruct Hn as [Hn]. apply (proj1 (Nat.leb_le 2 n)) in Hn.
  apply Qle_to_QleT'.
  destruct n as [|[|m]]; try lia.
  assert (HF2pos : 0 < q_fact (S (S (S m))))
    by (exact (QltT_to_Qlt _ _ (zz_qfact_pos (S (S (S m)))))).
  assert (Hdecomp : q_fact (S (S (S m)))
                    == q_fact (S m)
                       * (((Z.of_nat (S (S m)) + 1) * Z.of_nat (S (S m))) # 1)).
  { cbn [q_fact].
    rewrite (Qmult_assoc ((Z.of_nat (S (S (S m))) # 1))
                         ((Z.of_nat (S (S m)) # 1))
                         (((Z.of_nat (S m) # 1) * q_fact m))).
    rewrite (qeqT_imp_qeq _ _
               (zz_qmake_mul (Z.of_nat (S (S (S m)))) (Z.of_nat (S (S m))))).
    rewrite (Qmult_assoc (((Z.of_nat (S (S (S m))) * Z.of_nat (S (S m))) # 1))
                         ((Z.of_nat (S m) # 1))
                         (q_fact m)).
    rewrite (qeqT_imp_qeq _ _
               (zz_qmake_mul ((Z.of_nat (S (S (S m))) * Z.of_nat (S (S m)))%Z)
                             (Z.of_nat (S m)))).
    rewrite (Qmult_comm (Z.of_nat (S m) # 1) (q_fact m)).
    rewrite <- (Qmult_assoc (q_fact m)
                            ((Z.of_nat (S m) # 1))
                            ((((Z.of_nat (S (S m)) + 1) * Z.of_nat (S (S m))) # 1))).
    rewrite (qeqT_imp_qeq _ _
               (zz_qmake_mul (Z.of_nat (S m))
                             (((Z.of_nat (S (S m)) + 1) * Z.of_nat (S (S m)))%Z))).
    rewrite !Nat2Z.inj_succ.
    assert (Hc1 : Z.succ (Z.succ (Z.succ (Z.of_nat m))) = (Z.of_nat m + 3)%Z) by lia.
    assert (Hc2 : Z.succ (Z.succ (Z.of_nat m)) = (Z.of_nat m + 2)%Z) by lia.
    assert (Hc3 : Z.succ (Z.of_nat m) = (Z.of_nat m + 1)%Z) by lia.
    rewrite Hc1, Hc2, Hc3.
    assert (Hc4 : (((Z.of_nat m + 3) * (Z.of_nat m + 2)) * (Z.of_nat m + 1))%Z
                  = ((Z.of_nat m + 1) * (((Z.of_nat m + 2) + 1) * (Z.of_nat m + 2)))%Z)
      by ring.
    rewrite Hc4. apply Qmult_comm. }
  assert (Hqp : q_pow x (S (S (S m))) == q_pow x (S (S m)) * x)
    by (cbn [q_pow]; ring).
  assert (Hqp2 : q_pow x (S (S m)) == q_pow x (S m) * x)
    by (cbn [q_pow]; ring).
  assert (Hqf : q_fact (S m)
                * (((Z.of_nat (S (S m)) + 1) * Z.of_nat (S (S m))) # 1)
                == q_fact (S (S m)) * ((Z.of_nat (S (S (S m)))) # 1)).
  { rewrite <- Hdecomp.
    rewrite (Qmult_comm (q_fact (S (S m))) ((Z.of_nat (S (S (S m)))) # 1)).
    reflexivity. }
  assert (P1 : (q_pow x (S m) / q_fact (S m))
               * (x * (q_fact (S m)
                       * (((Z.of_nat (S (S m)) + 1) * Z.of_nat (S (S m))) # 1)))
               == q_pow x (S m)
                  * (x * (((Z.of_nat (S (S m)) + 1) * Z.of_nat (S (S m))) # 1))).
  { rewrite (Qmult_comm (q_fact (S m))
              ((((Z.of_nat (S (S m)) + 1) * Z.of_nat (S (S m))) # 1))).
    rewrite (Qmult_assoc x
                ((((Z.of_nat (S (S m)) + 1) * Z.of_nat (S (S m))) # 1))
                (q_fact (S m))).
    rewrite (Qmult_assoc (q_pow x (S m) / q_fact (S m))
                (x * (((Z.of_nat (S (S m)) + 1) * Z.of_nat (S (S m))) # 1))
                (q_fact (S m))).
    rewrite (qeqT_imp_qeq _ _
               (zz_qdiv_mul_cancel (q_pow x (S m))
                 (x * (((Z.of_nat (S (S m)) + 1) * Z.of_nat (S (S m))) # 1))
                 (q_fact (S m)) (zz_qfact_neq0 (S m)))).
    reflexivity. }
  assert (P2 : (q_pow x (S (S m)) / q_fact (S (S m)))
               * (x * (q_fact (S m)
                       * (((Z.of_nat (S (S m)) + 1) * Z.of_nat (S (S m))) # 1)))
               == q_pow x (S (S m)) * (x * ((Z.of_nat (S (S (S m)))) # 1))).
  { rewrite Hqf.
    rewrite (Qmult_comm (q_fact (S (S m))) ((Z.of_nat (S (S (S m)))) # 1)).
    rewrite (Qmult_assoc x ((Z.of_nat (S (S (S m)))) # 1) (q_fact (S (S m)))).
    rewrite (Qmult_assoc (q_pow x (S (S m)) / q_fact (S (S m)))
                (x * ((Z.of_nat (S (S (S m)))) # 1)) (q_fact (S (S m)))).
    rewrite (qeqT_imp_qeq _ _
               (zz_qdiv_mul_cancel (q_pow x (S (S m)))
                 (x * ((Z.of_nat (S (S (S m)))) # 1))
                 (q_fact (S (S m))) (zz_qfact_neq0 (S (S m))))).
    reflexivity. }
  assert (HsplitQ : ((Z.of_nat (S (S (S (S m))))) # 1)
                    == ((Z.of_nat (S (S (S m)))) # 1) + 1).
  { assert (Hw : forall w : Z, (w + 1)%Z # 1 == (w # 1) + 1).
    { intro w. unfold Qeq, Qplus, Qnum, Qden. cbn. ring. }
    assert (Hz4 : Z.of_nat (S (S (S (S m)))) = (Z.of_nat (S (S (S m))) + 1)%Z)
      by lia.
    rewrite Hz4. apply Hw. }
  assert (Hge : Qle (zz_qterm x (S m) + zz_qterm x (S (S m)))
                    (exp_partial (S (S m)) x)).
  { pose proof (zz_qexp_ge_two_terms x (S (S m)) Hx
                  ltac:(apply boolTrueT_intro; reflexivity)) as HH.
    replace (S (S m) - 1)%nat with (S m)%nat in HH by lia.
    exact (QleT'_to_Qle _ _ HH). }
  apply (Qle_trans _ ((zz_qterm x (S m) + zz_qterm x (S (S m))) * x)).
  - replace (S (S m) + 1)%nat with (S (S (S m)))%nat by lia.
    replace (S (S m) + 2)%nat with (S (S (S (S m))))%nat by lia.
    apply (proj1 (Qmult_le_r _ _ _ HF2pos)).
    unfold zz_qterm.
    rewrite (qeqT_imp_qeq _ _
               (zz_qdiv_mul_cancel (q_pow x (S (S (S m))))
                 ((Z.of_nat (S (S (S (S m))))) # 1)
                 (q_fact (S (S (S m)))) ltac:(apply zz_qfact_neq0))).
    rewrite Hdecomp.
    rewrite <- (Qmult_assoc
                  ((q_pow x (S m) / q_fact (S m))
                   + (q_pow x (S (S m)) / q_fact (S (S m))))
                  x
                  (q_fact (S m)
                   * (((Z.of_nat (S (S m)) + 1) * Z.of_nat (S (S m))) # 1))).
    rewrite (Qmult_plus_distr_l (q_pow x (S m) / q_fact (S m))
                                (q_pow x (S (S m)) / q_fact (S (S m)))
                                (x * (q_fact (S m)
                                      * (((Z.of_nat (S (S m)) + 1)
                                          * Z.of_nat (S (S m))) # 1)))).
    rewrite P1. rewrite P2.
    rewrite Hqp. rewrite HsplitQ.
    rewrite (Qmult_plus_distr_r (q_pow x (S (S m)) * x)
                                ((Z.of_nat (S (S (S m)))) # 1) 1).
    assert (Hswap : (q_pow x (S (S m)) * x) * ((Z.of_nat (S (S (S m)))) # 1)
                    + (q_pow x (S (S m)) * x) * 1
                    == (q_pow x (S (S m)) * x) * 1
                       + (q_pow x (S (S m)) * x) * ((Z.of_nat (S (S (S m)))) # 1))
      by ring.
    rewrite Hswap.
    apply QleT'_to_Qle. apply zz_qle_add.
    + apply Qle_to_QleT'.
      rewrite Qmult_1_r. rewrite Hqp2.
      assert (Hc5 : q_pow x (S m) * x * x == x * (q_pow x (S m) * x)) by ring.
      assert (Hc6 : q_pow x (S m)
                    * (x * (((Z.of_nat (S (S m)) + 1) * Z.of_nat (S (S m))) # 1))
                    == (((Z.of_nat (S (S m)) + 1) * Z.of_nat (S (S m))) # 1)
                       * (q_pow x (S m) * x)) by ring.
      rewrite Hc5. rewrite Hc6.
      apply Qmult_le_compat_r.
      * apply (Qle_trans x
                  ((Z.of_nat (S (S m)) * (Z.of_nat (S (S m)) + 1)) # 1)
                  (((Z.of_nat (S (S m)) + 1) * Z.of_nat (S (S m))) # 1)).
        -- exact (QleT'_to_Qle _ _ Hzle).
        -- unfold Qle, Qnum, Qden; cbn; nia.
      * apply Qmult_le_0_compat.
        -- apply QleT'_to_Qle. apply zz_qpow_pos. exact Hx.
        -- exact (QleT'_to_Qle _ _ Hx).
    + apply Qle_to_QleT'.
      assert (Hass1 : q_pow x (S (S m)) * x * ((Z.of_nat (S (S (S m)))) # 1)
                      == q_pow x (S (S m))
                         * (x * ((Z.of_nat (S (S (S m)))) # 1))) by ring.
      rewrite Hass1. apply Qle_refl.
  - apply Qmult_le_compat_r.
    + exact Hge.
    + exact (QleT'_to_Qle _ _ Hx).
Qed.

Theorem zz_qexp_upper : forall (x : Q) (n J : nat),
  QleT' (Qmake 0 1) x -> QltT x (Qmake (Z.of_nat (n + 2)) 1) ->
  BoolTrueT (Nat.leb 2 n) ->
  QleT' (exp_partial (n + J) x)
        (exp_partial n x
         * (((Z.of_nat (n + 2)) # 1) / (((Z.of_nat (n + 2)) # 1) - x))).
Proof.
  intros x n J Hx0 Hxn Hn.
  apply QltT_to_Qlt in Hxn.
  destruct Hn as [Hn]. apply (proj1 (Nat.leb_le 2 n)) in Hn.
  assert (HnB : BoolTrueT (Nat.leb 2 n)).
  { apply boolTrueT_intro. apply (proj2 (Nat.leb_le 2 n)). exact Hn. }
  assert (HD : 0 < (((Z.of_nat (n + 2)) # 1) - x)).
  { destruct (Qlt_le_dec 0 (((Z.of_nat (n + 2)) # 1) - x)) as [Hpos | Hneg].
    - exact Hpos.
    - exfalso.
      assert (Hdx : (((Z.of_nat (n + 2)) # 1) - x) + x
                    == ((Z.of_nat (n + 2)) # 1)) by ring.
      assert (Hstep : (((Z.of_nat (n + 2)) # 1) - x) + x <= x).
      { assert (Hzero : 0 + x == x) by ring.
        apply (Qle_trans _ (0 + x)).
        - apply QleT'_to_Qle. apply zz_qle_add;
            [apply Qle_to_QleT'; exact Hneg | apply qleT'_refl].
        - rewrite Hzero. apply Qle_refl. }
      rewrite Hdx in Hstep.
      exact (Qlt_irrefl x (Qlt_le_trans x _ x Hxn Hstep)). }
  assert (Hxle : x <= ((Z.of_nat n * (Z.of_nat n + 1)) # 1)).
  { apply (Qle_trans x ((Z.of_nat (n + 2)) # 1)).
    - apply (Qlt_le_weak x). exact Hxn.
    - unfold Qle, Qnum, Qden; cbn; nia. }
  apply Qle_to_QleT'.
  assert (Htarget : exp_partial n x
                    * (((Z.of_nat (n + 2)) # 1) / (((Z.of_nat (n + 2)) # 1) - x))
                    == (exp_partial n x * ((Z.of_nat (n + 2)) # 1))
                       / (((Z.of_nat (n + 2)) # 1) - x)).
  { unfold Qdiv. ring. }
  rewrite Htarget.
  apply QleT'_to_Qle. apply zz_qmul_d_le.
  - apply Qlt_to_QltT. exact HD.
  - apply Qle_to_QleT'.
    apply (Qle_trans _
            ((exp_partial n x
              + zz_qterm x (n + 1) * zz_qgeom (x / ((Z.of_nat (n + 2)) # 1)) J)
             * (((Z.of_nat (n + 2)) # 1) - x))).
    + apply Qmult_le_compat_r.
      * apply QleT'_to_Qle. apply zz_qexp_step_bound; assumption.
      * apply (Qlt_le_weak 0). exact HD.
    + rewrite (Qmult_plus_distr_l (exp_partial n x)
                (zz_qterm x (n + 1) * zz_qgeom (x / ((Z.of_nat (n + 2)) # 1)) J)
                (((Z.of_nat (n + 2)) # 1) - x)).
      apply (Qle_trans _ (exp_partial n x * (((Z.of_nat (n + 2)) # 1) - x)
                          + zz_qterm x (n + 1) * ((Z.of_nat (n + 2)) # 1))).
      * apply QleT'_to_Qle. apply zz_qle_add.
        -- apply qleT'_refl.
        -- apply Qle_to_QleT'.
           assert (Htt : (zz_qterm x (n + 1)
                          * zz_qgeom (x / ((Z.of_nat (n + 2)) # 1)) J)
                         * (((Z.of_nat (n + 2)) # 1) - x)
                         == (zz_qgeom (x / ((Z.of_nat (n + 2)) # 1)) J
                             * (((Z.of_nat (n + 2)) # 1) - x))
                            * zz_qterm x (n + 1)) by ring.
           assert (Htt2 : zz_qterm x (n + 1) * ((Z.of_nat (n + 2)) # 1)
                          == ((Z.of_nat (n + 2)) # 1) * zz_qterm x (n + 1))
             by ring.
           rewrite Htt. rewrite Htt2.
           apply Qmult_le_compat_r.
           ++ apply QleT'_to_Qle. apply zz_qgeom_tail_le; assumption.
           ++ apply QleT'_to_Qle. apply zz_qterm_pos. exact Hx0.
      * apply (Qle_trans _ (exp_partial n x * (((Z.of_nat (n + 2)) # 1) - x)
                            + exp_partial n x * x)).
        -- apply QleT'_to_Qle. apply zz_qle_add.
           ++ apply qleT'_refl.
           ++ apply (zz_qexp_core_claim x n Hx0 (Qle_to_QleT' _ _ Hxle) HnB).
        -- assert (Hjoin : exp_partial n x * (((Z.of_nat (n + 2)) # 1) - x)
                           + exp_partial n x * x
                           == exp_partial n x
                              * (((Z.of_nat (n + 2)) # 1) - x + x)) by ring.
           rewrite Hjoin.
           assert (Hdx2 : (((Z.of_nat (n + 2)) # 1) - x + x)
                          == ((Z.of_nat (n + 2)) # 1)) by ring.
           rewrite Hdx2. apply Qle_refl.
Qed.

(* ============================================================ *)
(* Section 3. Numeric anchor                                    *)
(* ============================================================ *)

(* The 41st Taylor partial sum of e^20 lies below 664,000,000; the exact
   value is 485,152,859.44... (true e^20 = 485,165,195.40...), cross-checked
   by independent exact rational arithmetic before this statement was fixed.
   Consumption: with X0 = 664,000,000 this yields ln X0 >= 20 once the
   analytic side is discharged, and 20^3 = 8000 >= 6600 fixes
   eps0 = 1/6600. *)
Theorem zz_qexp_e20_below_X0 :
  BidT (Qle_bool (exp_partial 40%nat (Qmake 20 1)) (Qmake 664000000 1)).
Proof.
  apply BidT_intro. vm_compute. reflexivity.
Qed.

(* ============================================================ *)
(* Section 4. Assumption audit                                  *)
(* ============================================================ *)

Print Assumptions zz_qexp_partial_mono.
Print Assumptions zz_qexp_upper.
Print Assumptions zz_qexp_e20_below_X0.
Print Assumptions zz_qle_add_r0.
Print Assumptions zz_qle_add.
Print Assumptions zz_qmult_inv_l.
Print Assumptions zz_qmul_neq0.
Print Assumptions zz_qfact_pos.
Print Assumptions zz_qfact_neq0.
Print Assumptions zz_qle0_add.
Print Assumptions zz_qexp_ge_0.
Print Assumptions zz_qle_add_l0.
Print Assumptions zz_qterm_0.
Print Assumptions zz_qterm_S_mul.
Print Assumptions zz_qterm_pos.
Print Assumptions zz_qexp_ge_last.
Print Assumptions zz_qexp_ge_two_terms.
Print Assumptions zz_qpown_pos.
Print Assumptions zz_qgeom_mult.
Print Assumptions zz_qdiv_le.
Print Assumptions zz_qdiv_pos.
Print Assumptions zz_qpow_pos.
Print Assumptions zz_qterm_decay.
Print Assumptions zz_qexp_step_bound.
Print Assumptions zz_qmul_div_r.
Print Assumptions zz_qgeom_tail_le.
Print Assumptions zz_qdiv_mul_cancel.
Print Assumptions zz_qmake_mul.
Print Assumptions zz_qmul_d_le.
Print Assumptions zz_qexp_core_claim.

From Stdlib Require Import Extraction.
Separate Extraction exp_partial q_pow q_fact qpown zz_qterm zz_qgeom
  zz_qexp_partial_mono zz_qexp_core_claim zz_qexp_upper
  zz_qexp_e20_below_X0.
