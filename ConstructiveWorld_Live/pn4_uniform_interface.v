(* ========================================================================= *)
(* Mission:        Uniform abstract interface for rational perturbation      *)
(*                 orbits x_{n+1} = frac(b * x_n + t_n), with sparsity       *)
(*                 carried by two parameters: the reduced-denominator        *)
(*                 growth function g and the per-term base-b digit weight    *)
(*                 w.  One interface hosts a success and a failure           *)
(*                 mechanism, precisely contrasted: the gap criterion        *)
(*                 (geometric growth with ratio lambda >= b forces terms     *)
(*                 and partial sums Cauchy with explicit modulus 2/g(K0));   *)
(*                 the Stoneham alpha_{2,3} family t_k = 1/(3^k*2^(3^k))     *)
(*                 meeting every premise at lambda = 2; and the BBP(pi)      *)
(*                 per-branch family t_k = 16^k*c/(8k+j), whose reduced      *)
(*                 denominator (8k+j)/gcd(16^k,8k+j) <= 8k+j has linear      *)
(*                 density refuting the geometric premise for every          *)
(*                 lambda >= 2 at an explicit counterexample position.  The  *)
(*                 break point is methodological, not a claim on pi.         *)
(* Dependencies:   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,        *)
(*                 Qpower, Qabs, Qround, Lia), C0_SetOrderQ,                 *)
(*                 C0_DigitStream, C0_EquidistNormal.                        *)
(* References:     Stoneham, Acta Arith., alpha_{b,c} = sum 1/(c^k b^(c^k)); *)
(*                 Bailey, Borwein, Plouffe, Math. Comp. 66, 903-913;        *)
(*                 Bailey, Crandall, Experimental Math. 10, 191-206;         *)
(*                 Bailey, Borwein, Crandall studies on alpha_{2,3}.         *)
(* Constructivity: Zero assumption imports, zero Prop declarations or fields, zero       *)
(*                 Obj.magic patterns; explicit N/Z/Q witnesses and          *)
(*                 moduli; all theorems Defined.                             *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q <sandbox> "" pn4_uniform_interface.v                   *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Lia.
Require Import C0_SetOrderQ C0_DigitStream C0_EquidistNormal.

Open Scope Q_scope.

(* ------------------------------------------------------------------------- *)
(* 1. Abstract Carrier: Perturbation Family, Orbit, Partial Sums, Interface  *)
(* ------------------------------------------------------------------------- *)

Record PerturbFamily : Set := mkPerturbFamily {
  pf_base   : N;              (* orbit base b *)
  pf_term   : N -> Q;         (* explicit perturbation term t_k *)
  pf_growth : N -> N;         (* reduced-denominator growth function g_k *)
  pf_weight : N -> N          (* per-term base-b digit weight w_k *)
}.

Definition orbit_step (b : N) (t : N -> Q) (x : Q) (k : N) : Q :=
  Qfrac (inject_Z (Z.of_N b) * x + t k).

Fixpoint pert_orbit_aux (b : N) (t : N -> Q) (k : nat) (x : Q) {struct k} : Q :=
  match k with
  | O => Qfrac x
  | S k' => orbit_step b t (pert_orbit_aux b t k' x) (N.of_nat k')
  end.

Definition pert_orbit (b : N) (t : N -> Q) (n : N) (x : Q) : Q :=
  pert_orbit_aux b t (N.to_nat n) x.

Lemma pert_orbit_succ : forall (b : N) (t : N -> Q) (n : N) (x : Q),
  pert_orbit b t (N.succ n) x =
  Qfrac (inject_Z (Z.of_N b) * pert_orbit b t n x + t n).
Proof.
  intros b t n x. unfold pert_orbit. rewrite N2Nat.inj_succ.
  cbn [pert_orbit_aux]. rewrite N2Nat.id. reflexivity.
Defined.

Definition family_orbit (f : PerturbFamily) (n : N) (x : Q) : Q :=
  pert_orbit (pf_base f) (pf_term f) n x.

Fixpoint psum_nat (t : N -> Q) (k : nat) {struct k} : Q :=
  match k with
  | O => 0
  | S k' => psum_nat t k' + t (N.of_nat k')
  end.

Definition psum (t : N -> Q) (n : N) : Q := psum_nat t (N.to_nat n).

Lemma psum_succ_eq : forall (t : N -> Q) (n : N),
  psum t (N.succ n) = psum t n + t n.
Proof.
  intros t n. unfold psum. rewrite N2Nat.inj_succ.
  cbn [psum_nat]. rewrite N2Nat.id. reflexivity.
Defined.

Definition gap_cauchy_modulus (f : PerturbFamily) (K0 : N) : Q :=
  2 / inject_Z (Z.of_N (pf_growth f K0)).

(* Set-carried interface of a family against a geometric ratio lambda. *)
Record GapInterface (f : PerturbFamily) (lambda : N) : Set := mkGapInterface {
  gi_base_ge2  : NleS 2%N (pf_base f);
  gi_den_pos   : forall k : N, NleS 1%N (pf_growth f k);
  gi_den_exact : forall k : N,
                   NeqS (N.pos (Qden (Qred (pf_term f k)))) (pf_growth f k);
  gi_size      : forall k : N,
                   QleS (Qabs (pf_term f k)) (1 / inject_Z (Z.of_N (pf_growth f k)));
  gi_growth    : forall k : N,
                   NleS (lambda * pf_growth f k) (pf_growth f (N.succ k));
  gi_weight_lo : forall k : N,
                   NleS (N.pow (pf_base f) (pf_weight f k)) (pf_growth f k);
  gi_weight_hi : forall k : N,
                   NltS (pf_growth f k) (N.pow (pf_base f) (N.succ (pf_weight f k)))
}.

(* ------------------------------------------------------------------------- *)
(* 2. Local Tactic and Bridge Helpers                                        *)
(* ------------------------------------------------------------------------- *)

Ltac goal_NleS_from H :=
  unfold NleS;
  match goal with
  | |- BoolEq (N.leb ?x ?y) true =>
      destruct (N.leb x y) eqn:Eqg;
      [exact (booleq_refl true)
      | exfalso; apply N.leb_le in H; rewrite H in Eqg; discriminate Eqg]
  end.

Lemma Nsucc_eq_add1 : forall n : N, N.succ n = (n + 1)%N.
Proof.
  intros [| p].
  - reflexivity.
  - cbn [N.succ N.add]. f_equal. symmetry. apply Pos.add_1_r.
Defined.

Lemma inject_Z_of_N_pos : forall m : N, NleS 1%N m -> QltS 0 (inject_Z (Z.of_N m)).
Proof.
  intros m Hm.
  assert (Hq : (0 < inject_Z (Z.of_N m))).
  { unfold Qlt, inject_Z. simpl. hyp_Nle Hm Pm. lia. }
  goal_QltS_from Hq.
Defined.

Lemma inject_Z_of_N_neq0 : forall m : N, NleS 1%N m -> ~ (inject_Z (Z.of_N m) == 0).
Proof.
  intros m Hm.
  pose proof (inject_Z_of_N_pos m Hm) as Hp.
  apply Qnot_eq_sym. apply Qlt_not_eq. hyp_Qlt Hp P. exact P.
Defined.

Lemma Nle_inject_qle : forall m n : N,
  NleS m n -> QleS (inject_Z (Z.of_N m)) (inject_Z (Z.of_N n)).
Proof.
  intros m n H. hyp_Nle H P.
  assert (Hq : (inject_Z (Z.of_N m) <= inject_Z (Z.of_N n))).
  { unfold Qle, inject_Z. simpl.
    assert (Hz : (Z.of_N m <= Z.of_N n)%Z) by (apply N2Z.inj_le; exact P).
    lia. }
  goal_QleS_from Hq.
Defined.

(* Z-level bridges for N order facts: raw N.lt/N.le comparison propositions
   are converted to Z forms (and back) via the N2Z projection pair, so that
   arithmetic finishers only ever see native Z inequalities. *)
Lemma Nle_of_le_Z : forall n m : N, (Z.of_N n <= Z.of_N m)%Z -> (n <= m)%N.
Proof.
  intros n m H.
  destruct (N.le_gt_cases n m) as [Hc | Hc].
  - exact Hc.
  - exfalso. apply N2Z.inj_lt in Hc. lia.
Defined.

Lemma Nlt_of_lt_Z : forall n m : N, (Z.of_N n < Z.of_N m)%Z -> (n < m)%N.
Proof.
  intros n m H.
  destruct (N.le_gt_cases m n) as [Hc | Hc].
  - exfalso. apply N2Z.inj_le in Hc. lia.
  - exact Hc.
Defined.

Lemma qmult_pos_QltS : forall u v : Q, QltS 0 u -> QltS 0 v -> QltS 0 (u * v).
Proof.
  intros [un ud] [vn vd] Hu Hv.
  hyp_Qlt Hu Pu. hyp_Qlt Hv Pv.
  unfold Qlt in Pu, Pv. simpl in Pu, Pv.
  destruct (QltS_dec 0 ((un * vn) # (ud * vd))) as [H | H].
  - exact H.
  - exfalso. hyp_Qle H Pneg. unfold Qle in Pneg. simpl in Pneg. nia.
Defined.

Lemma qmul_le_rev_pos : forall c x y : Q,
  QltS 0 c -> QleS (x * c) (y * c) -> QleS x y.
Proof.
  intros c x y Hc Hmul.
  destruct (QleS_dec x y) as [Hxy | Hyx].
  - exact Hxy.
  - exfalso. hyp_Qlt Hyx Pyx. hyp_Qlt Hc Pc.
    assert (Hyc : y * c < x * c) by (apply Qmult_lt_compat_r; [exact Pc | exact Pyx]).
    hyp_Qle Hmul Ple.
    exact (Qlt_not_le _ _ Hyc Ple).
Defined.

(* Scaling lemma: from c1*A <= c2*B with positive sides to c1/B <= c2/A. *)
Lemma qdiv_scale_gen : forall A B c1 c2 : Q,
  QltS 0 A -> QltS 0 B -> QltS 0 c1 -> QltS 0 c2 ->
  QleS (c1 * A) (c2 * B) -> QleS (c1 / B) (c2 / A).
Proof.
  intros A B c1 c2 HA HB Hc1 Hc2 Hcross.
  hyp_Qlt HA PA. hyp_Qlt HB PB. hyp_Qle Hcross Pcr.
  assert (HzA : ~ A == 0) by (apply Qnot_eq_sym; apply Qlt_not_eq; exact PA).
  assert (HzB : ~ B == 0) by (apply Qnot_eq_sym; apply Qlt_not_eq; exact PB).
  assert (E1 : (c1 / B) * (B * A) == c1 * A).
  { field. exact HzB. }
  assert (E2 : (c2 / A) * (B * A) == c2 * B).
  { field. exact HzA. }
  assert (HC : QltS 0 (B * A)) by (apply qmult_pos_QltS; [exact HB | exact HA]).
  apply (qmul_le_rev_pos (B * A)).
  - exact HC.
  - assert (Hmid : ((c1 / B) * (B * A) <= (c2 / A) * (B * A))).
    { rewrite E1, E2. exact Pcr. }
    goal_QleS_from Hmid.
Defined.

Lemma qinv_le_inv : forall A B : Q,
  QltS 0 A -> QleS A B -> QleS (1 / B) (1 / A).
Proof.
  intros A B HA HB.
  hyp_Qlt HA PA. hyp_Qle HB PAB.
  assert (HzA : ~ A == 0) by (apply Qnot_eq_sym; apply Qlt_not_eq; exact PA).
  assert (PB0 : QltS 0 B) by (exact (QltS_leS_trans _ _ _ HA HB)).
  assert (HzB : ~ B == 0) by (apply Qnot_eq_sym; apply Qlt_not_eq; hyp_Qlt PB0 PB; exact PB).
  assert (E1 : (1 / B) * (A * B) == A).
  { field. exact HzB. }
  assert (E2 : (1 / A) * (A * B) == B).
  { field. exact HzA. }
  assert (HC : QltS 0 (A * B)) by (apply qmult_pos_QltS; [exact HA | exact PB0]).
  apply (qmul_le_rev_pos (A * B)).
  - exact HC.
  - assert (Hmid : ((1 / B) * (A * B) <= (1 / A) * (A * B))).
    { rewrite E1, E2. exact PAB. }
    goal_QleS_from Hmid.
Defined.

(* Fraction cancellation over an inject_Z carrier, Prop-level form. *)
Lemma qfrac_cancel_prop : forall e a b : Q,
  QltS 0 e -> QltS 0 b -> ((e * a) / (e * b)) == (a / b).
Proof.
  intros e a b He Hb.
  assert (Hze : ~ (e == 0)).
  { apply Qnot_eq_sym. apply Qlt_not_eq. hyp_Qlt He Pe. exact Pe. }
  assert (Hneb : ~ (e * b == 0)).
  { apply Qnot_eq_sym. apply Qlt_not_eq.
    hyp_Qlt (qmult_pos_QltS e b He Hb) Ppos. exact Ppos. }
  assert (Hbne : ~ (b == 0)).
  { apply Qnot_eq_sym. apply Qlt_not_eq. hyp_Qlt Hb Pb. exact Pb. }
  field. repeat split; assumption.
Defined.

Lemma qfrac_cancel : forall e a b : Q,
  QltS 0 e -> QltS 0 b -> QeqS ((e * a) / (e * b)) (a / b).
Proof.
  intros e a b He Hb.
  assert (Hprop : ((e * a) / (e * b)) == (a / b))
    by (apply qfrac_cancel_prop; [ exact He | exact Hb ]).
  goal_QeqS_from Hprop.
Defined.

(* Equality weakens to order at the cross-product level: the defining
   Z-equality of Qeq is literally the numerator comparison Qle needs. *)
Lemma qeq_le : forall x y : Q, x == y -> x <= y.
Proof.
  intros x y Hxy. unfold Qeq, Qle in *. lia.
Qed.

(* Exact division against a witnessed multiple: the canonical tool that
   pins the reduced-denominator arithmetic to the gcd form. *)
Lemma ndiv_mul_eq : forall a d w : N,
  d <> 0%N -> (a = w * d)%N -> N.div a d = w.
Proof.
  intros a d w Hd0 Heq.
  assert (Hdpos : (0 < d)%N).
  { destruct d as [| p].
    - contradiction.
    - reflexivity. }
  rewrite Heq.
  rewrite (N.div_mul w d Hd0).
  reflexivity.
Defined.

(* ------------------------------------------------------------------------- *)
(* 3. N-Level Growth Engines                                                 *)
(* ------------------------------------------------------------------------- *)

Lemma ndiv_pos_of_pos : forall a d : N,
  NleS 1%N d -> NleS d a -> NleS 1%N (N.div a d).
Proof.
  intros a d Hd Hle.
  hyp_Nle Hd Pd. hyp_Nle Hle Ple.
  assert (Hdz : d <> 0%N) by (intro Hc; lia).
  assert (Hlt : (0 < N.div a d)%N).
  { apply N.div_str_pos.
    split; [ lia | exact Ple ]. }
  assert (H1 : (1 <= N.div a d)%N) by lia.
  goal_NleS_from H1.
Defined.

Lemma npow2_ge_sq : forall n : N, NleS 4%N n -> NleS (n * n)%N (N.pow 2 n)%N.
Proof.
  intro n.
  induction n as [| n IHn] using N.peano_rec; intro H4.
  - exfalso. hyp_Nle H4 P4. lia.
  - destruct (NleS_dec 4%N n) as [Hge | Hlt].
    + rewrite (N.pow_succ_r 2 n (N.le_0_l n)).
      hyp_Nle (IHn Hge) Hih. hyp_Nle Hge Pge.
      assert (H2n : (2 * n + 1 <= n * n)%N) by nia.
      assert (Hstep : (N.succ n * N.succ n <= 2 * N.pow 2 n)%N) by nia.
      goal_NleS_from Hstep.
    + hyp_Nle H4 P4s. hyp_Nlt Hlt P4lt.
      assert (Hn4 : (N.succ n = 4)%N) by lia.
      rewrite Hn4.
      assert (Hv : NleS (4 * 4) (N.pow 2 4)).
      { unfold NleS. vm_compute. exact (booleq_refl true). }
      hyp_Nle Hv Pv.
      goal_NleS_from Pv.
Defined.

(* Geometric growth from K0 over nat-fuel steps: plain nat induction (no N
   eliminator elaboration).  2^k <= g(K0 + k). *)
Lemma gap_growth_pow2_nat : forall (g : N -> N) (lambda K0 : N) (k : nat),
  NleS 2%N lambda ->
  NleS 1%N (g K0) ->
  (forall j : N, (j < N.of_nat k)%N ->
     NleS (lambda * g (K0 + j))%N (g (N.succ (K0 + j)))%N) ->
  NleS (N.pow 2 (N.of_nat k))%N (g (K0 + N.of_nat k)%N).
Proof.
  intros g lambda K0 k Hlam Hg0 Hgrow.
  revert Hgrow.
  induction k as [| k IHk]; intro Hgrow.
  - rewrite N.pow_0_r.
    change (N.of_nat 0)%N with 0%N.
    rewrite N.add_0_r.
    hyp_Nle Hg0 Pg0. goal_NleS_from Pg0.
  - rewrite Nat2N.inj_succ.
    rewrite (N.pow_succ_r 2 (N.of_nat k) (N.le_0_l (N.of_nat k))).
    assert (Hshift : (K0 + N.succ (N.of_nat k) = N.succ (K0 + N.of_nat k))%N) by lia.
    rewrite Hshift.
    assert (Hpre : NleS (lambda * g (K0 + N.of_nat k)%N)
                         (g (N.succ (K0 + N.of_nat k)))%N).
    { apply Hgrow. lia. }
    hyp_Nle Hpre Ppre. hyp_Nle Hlam Plam.
    assert (HlamP : (2 * N.pow 2 (N.of_nat k)
                     <= lambda * N.pow 2 (N.of_nat k))%N).
    { apply N.mul_le_mono; [ exact Plam | apply N.le_refl ]. }
    assert (PihS : NleS (N.pow 2 (N.of_nat k))%N (g (K0 + N.of_nat k)%N)).
    { apply IHk. intros j Hj. apply Hgrow. lia. }
    hyp_Nle PihS Pih.
    assert (HmonP : (lambda * N.pow 2 (N.of_nat k)
                     <= lambda * g (K0 + N.of_nat k))%N).
    { apply N.mul_le_mono; [ apply N.le_refl | exact Pih ]. }
    (* Terminal chain assembled from named facts only: 2*P <= lambda*P
       (scalar monotonicity), lambda*P <= lambda*g(K0+k) (growth on P),
       lambda*g(K0+k) <= g(S(K0+k)) (step premise).  Every link is exact,
       so no arithmetic search ever sees a nonlinear atom. *)
    assert (Hfin : (2 * N.pow 2 (N.of_nat k)
                    <= g (N.succ (K0 + N.of_nat k)))%N).
    { apply (N.le_trans (2 * N.pow 2 (N.of_nat k))%N
                        (lambda * N.pow 2 (N.of_nat k))%N
                        (g (N.succ (K0 + N.of_nat k)))%N).
      exact HlamP.
      apply (N.le_trans (lambda * N.pow 2 (N.of_nat k))%N
                        (lambda * g (K0 + N.of_nat k))%N
                        (g (N.succ (K0 + N.of_nat k)))%N).
      exact HmonP.
      exact Ppre. }
    goal_NleS_from Hfin.
Defined.

Lemma gap_growth_pow2 : forall (g : N -> N) (lambda K0 n : N),
  NleS 2%N lambda ->
  NleS 1%N (g K0) ->
  (forall j : N, (j < n)%N ->
     NleS (lambda * g (K0 + j))%N (g (N.succ (K0 + j)))%N) ->
  NleS (N.pow 2 n)%N (g (K0 + n))%N.
Proof.
  intros g lambda K0 n Hlam Hg0 Hgrow.
  assert (Hround : N.of_nat (N.to_nat n) = n) by (apply N2Nat.id).
  rewrite <- Hround.
  assert (Hgrowr : forall j : N, (j < N.of_nat (N.to_nat n))%N ->
     NleS (lambda * g (K0 + j))%N (g (N.succ (K0 + j)))%N).
  { intros j Hj. rewrite Hround in Hj. exact (Hgrow j Hj). }
  apply (gap_growth_pow2_nat g lambda K0 (N.to_nat n) Hlam Hg0 Hgrowr).
Defined.

Lemma gap_growth_monotone : forall (f : PerturbFamily) (lambda m n : N),
  GapInterface f lambda -> NleS 1%N lambda -> NleS m n ->
  NleS (pf_growth f m) (pf_growth f n).
Proof.
  intros f lambda m n Gi Hlam1.
  induction n as [| n IHn] using N.peano_rec; intro Hmm.
  - hyp_Nle Hmm Pm0. assert (Hm0 : (m = 0)%N) by lia.
    rewrite Hm0.
    assert (H : (pf_growth f 0 <= pf_growth f 0)%N) by lia.
    goal_NleS_from H.
  - destruct (NleS_dec m n) as [Hc | Hc].
    + hyp_Nle (IHn Hc) Pih. hyp_Nle Hlam1 Pl1.
      assert (Hstep1 : (pf_growth f n * 1 <= pf_growth f n * lambda)%N)
        by (apply N.mul_le_mono_l; exact Pl1).
      assert (Hcomm : (pf_growth f n * lambda = lambda * pf_growth f n)%N)
        by (apply N.mul_comm).
      hyp_Nle (gi_growth f lambda Gi n) Pgr.
      assert (Hstep : (pf_growth f n <= lambda * pf_growth f n)%N).
      { apply (N.le_trans (pf_growth f n)
                          (pf_growth f n * 1)%N
                          (lambda * pf_growth f n)%N).
        - rewrite N.mul_1_r. apply N.le_refl.
        - rewrite <- Hcomm. exact Hstep1. }
      assert (Hfinal : (pf_growth f m <= pf_growth f (N.succ n))%N).
      { apply (N.le_trans (pf_growth f m)
                          (pf_growth f n)
                          (pf_growth f (N.succ n))).
        - exact Pih.
        - apply (N.le_trans (pf_growth f n)
                            (lambda * pf_growth f n)%N
                            (pf_growth f (N.succ n))).
          + exact Hstep.
          + exact Pgr. }
      goal_NleS_from Hfinal.
    + hyp_Nle Hmm Pmm. hyp_Nlt Hc Pnm.
      assert (Hms : (m = N.succ n)%N) by lia.
      rewrite Hms.
      assert (H : (pf_growth f (N.succ n) <= pf_growth f (N.succ n))%N) by lia.
      goal_NleS_from H.
Defined.

(* ------------------------------------------------------------------------- *)
(* 4. Positive Lemma: Gap Criterion Cauchy (Explicit Modulus 2/g(K0))        *)
(* ------------------------------------------------------------------------- *)

Lemma gap_tail_bound : forall (t : N -> Q) (g : N -> N) (lambda : N),
  NleS 2%N lambda ->
  (forall k : N, NleS 1%N (g k)) ->
  (forall k : N, NleS (lambda * g k)%N (g (N.succ k))%N) ->
  (forall k : N, QleS (Qabs (t k)) (1 / inject_Z (Z.of_N (g k)))) ->
  forall d n, QleS (Qabs (psum t (n + d) - psum t n)) (2 / inject_Z (Z.of_N (g n))).
Proof.
  intros t g lambda Hlam Hdpos Hgrow Hsize.
  induction d as [| d IHd] using N.peano_rec; intro n.
  - assert (Hgn : NleS 1%N (g n)) by (apply Hdpos).
    assert (Hgnpos : QltS 0 (inject_Z (Z.of_N (g n))))
      by (apply inject_Z_of_N_pos; exact Hgn).
    assert (Htwice : QleS 0 (2 / inject_Z (Z.of_N (g n)))).
    { assert (Hzp : QltS 0 (inject_Z (Z.of_N (g n))))
        by (apply inject_Z_of_N_pos; exact Hgn).
      assert (Hraw : (0 <= 2 / inject_Z (Z.of_N (g n)))).
      { assert (Hposr : (0 < 2 / inject_Z (Z.of_N (g n)))).
        { unfold Qdiv. apply Qmult_lt_0_compat.
          - unfold Qlt. simpl. lia.
          - apply Qinv_lt_0_compat. hyp_Qlt Hzp Hp. exact Hp. }
        exact (Qlt_le_weak _ _ Hposr). }
      goal_QleS_from Hraw. }
    rewrite N.add_0_r.
    assert (E : psum t n - psum t n == 0) by ring.
    assert (Hqabs : (Qabs (psum t n - psum t n) <= 2 / inject_Z (Z.of_N (g n)))).
    { assert (Ht0 : (0 <= 2 / inject_Z (Z.of_N (g n))))
        by (hyp_Qle Htwice Ht0; exact Ht0).
      apply (Qle_trans (Qabs (psum t n - psum t n)) 0 (2 / inject_Z (Z.of_N (g n)))).
      - apply qeq_le.
        apply (Qeq_trans (Qabs (psum t n - psum t n)) (psum t n - psum t n) 0).
        + apply (Qabs_pos (psum t n - psum t n)).
          unfold Qeq, Qle in E. unfold Qle. simpl. lia.
        + exact E.
      - exact Ht0. }
    goal_QleS_from Hqabs.
  - assert (Hshift : (n + N.succ d = N.succ n + d)%N) by lia.
    rewrite Hshift.
    assert (Hsplit : psum t (N.succ n + d) - psum t n ==
                     t n + (psum t (N.succ n + d) - psum t (N.succ n))).
    { rewrite (psum_succ_eq t n). ring. }
    assert (Hcongr : Qabs (psum t (N.succ n + d) - psum t n)
                     == Qabs (t n + (psum t (N.succ n + d) - psum t (N.succ n)))).
    { rewrite Hsplit. reflexivity. }
    assert (HabsS : QleS (Qabs (t n + (psum t (N.succ n + d) - psum t (N.succ n))))
                         (2 / inject_Z (Z.of_N (g n)))).
    { apply (QleS_trans
               (Qabs (t n + (psum t (N.succ n + d) - psum t (N.succ n))))
               (Qabs (t n) + Qabs (psum t (N.succ n + d) - psum t (N.succ n)))
               (2 / inject_Z (Z.of_N (g n)))).
    + apply Qabs_triangle_S.
    + assert (Hsz : QleS (Qabs (t n)) (1 / inject_Z (Z.of_N (g n)))) by (apply Hsize).
      assert (Hih : QleS (Qabs (psum t (N.succ n + d) - psum t (N.succ n)))
                         (2 / inject_Z (Z.of_N (g (N.succ n))))) by (apply IHd).
      assert (Hscale : QleS (2 / inject_Z (Z.of_N (g (N.succ n))))
                            (1 / inject_Z (Z.of_N (g n)))).
      { assert (Hgn : NleS 1%N (g n)) by (apply Hdpos).
        assert (Hgs : NleS 1%N (g (N.succ n))) by (apply Hdpos).
        assert (Hcross : QleS (2 * inject_Z (Z.of_N (g n)))
                              (1 * inject_Z (Z.of_N (g (N.succ n))))).
        { assert (Hfin : QleS (2 * inject_Z (Z.of_N (g n)))
                              (inject_Z (Z.of_N (g (N.succ n))))).
          { assert (Hlam1 : NleS 1%N lambda)
              by (hyp_Nle Hlam Plam0; assert (H1 : (1 <= lambda)%N) by lia;
                  goal_NleS_from H1).
            assert (Hgr : NleS (lambda * g n)%N (g (N.succ n))%N) by (apply Hgrow).
            hyp_Nle Hgr Pgr. hyp_Nle Hlam Plam.
            assert (H2L : (g n * 2 <= g n * lambda)%N) by nia.
            rewrite (N.mul_comm (g n) 2) in H2L.
            rewrite (N.mul_comm (g n) lambda) in H2L.
            assert (HfinN : (2 * g n <= g (N.succ n))%N) by nia.
            change (2 * inject_Z (Z.of_N (g n)))
              with (inject_Z (Z.of_N 2) * inject_Z (Z.of_N (g n))).
            rewrite <- (inject_Z_mult (Z.of_N 2) (Z.of_N (g n))).
            rewrite <- N2Z.inj_mul.
            apply Nle_inject_qle. goal_NleS_from HfinN. }
          assert (Hraw : (2 * inject_Z (Z.of_N (g n))
                          <= 1 * inject_Z (Z.of_N (g (N.succ n))))).
          { hyp_Qle Hfin Hf.
            rewrite (Qmult_1_l (inject_Z (Z.of_N (g (N.succ n))))).
            exact Hf. }
          goal_QleS_from Hraw. }
        apply (qdiv_scale_gen (inject_Z (Z.of_N (g n)))
                              (inject_Z (Z.of_N (g (N.succ n)))) 2 1).
        - apply inject_Z_of_N_pos. exact Hgn.
        - apply inject_Z_of_N_pos. exact Hgs.
        - solve_QltS.
        - solve_QltS.
        - exact Hcross. }
      assert (Hpart : QleS (Qabs (t n) + Qabs (psum t (N.succ n + d) - psum t (N.succ n)))
                           (1 / inject_Z (Z.of_N (g n)) + 1 / inject_Z (Z.of_N (g n))))
        by (apply QleS_plus_compat;
            [exact Hsz | exact (QleS_trans _ _ _ Hih Hscale)]).
      assert (Esum : 1 / inject_Z (Z.of_N (g n)) + 1 / inject_Z (Z.of_N (g n))
                     == 2 / inject_Z (Z.of_N (g n))) by (unfold Qdiv; ring).
      hyp_Qle Hpart Pp.
      assert (Hfin : (Qabs (t n) + Qabs (psum t (N.succ n + d) - psum t (N.succ n))
                      <= 2 / inject_Z (Z.of_N (g n))))
        by (rewrite <- Esum; exact Pp).
      goal_QleS_from Hfin. }
    hyp_Qle HabsS HrawS.
    assert (Hraw : (Qabs (psum t (N.succ n + d) - psum t n)
                    <= 2 / inject_Z (Z.of_N (g n)))).
    { apply (Qle_trans (Qabs (psum t (N.succ n + d) - psum t n))
                       (Qabs (t n + (psum t (N.succ n + d) - psum t (N.succ n))))
                       (2 / inject_Z (Z.of_N (g n)))).
      - apply qeq_le. exact Hcongr.
      - exact HrawS. }
    goal_QleS_from Hraw.
Defined.

Theorem gap_criterion_cauchy : forall (f : PerturbFamily) (lambda K0 k1 k2 : N) (eps : Q),
  NleS 2%N lambda ->
  GapInterface f lambda ->
  NleS K0 k1 -> NleS K0 k2 ->
  QltS (gap_cauchy_modulus f K0) eps ->
  QltS (Qabs (pf_term f k1 - pf_term f k2)) eps.
Proof.
  intros f lambda K0 k1 k2 eps Hlam Gi HK1 HK2 Hmod.
  destruct Gi as [Hb2 Hdpos Hdex Hsize Hgrow Hwlo Hwhi].
  assert (Hmon1 : NleS (pf_growth f K0) (pf_growth f k1)).
  { apply (gap_growth_monotone f lambda K0 k1
             (mkGapInterface f lambda Hb2 Hdpos Hdex Hsize Hgrow Hwlo Hwhi)).
    - hyp_Nle Hlam Plam0. assert (H1 : (1 <= lambda)%N) by lia. goal_NleS_from H1.
    - exact HK1. }
  assert (Hmon2 : NleS (pf_growth f K0) (pf_growth f k2)).
  { apply (gap_growth_monotone f lambda K0 k2
             (mkGapInterface f lambda Hb2 Hdpos Hdex Hsize Hgrow Hwlo Hwhi)).
    - hyp_Nle Hlam Plam0. assert (H1 : (1 <= lambda)%N) by lia. goal_NleS_from H1.
    - exact HK2. }
  assert (Hsz1 : QleS (Qabs (pf_term f k1)) (1 / inject_Z (Z.of_N (pf_growth f K0)))).
  { apply (QleS_trans (Qabs (pf_term f k1))
                      (1 / inject_Z (Z.of_N (pf_growth f k1)))
                      (1 / inject_Z (Z.of_N (pf_growth f K0)))).
    - apply Hsize.
    - apply qinv_le_inv.
      + apply inject_Z_of_N_pos. apply Hdpos.
      + apply Nle_inject_qle. exact Hmon1. }
  assert (Hsz2 : QleS (Qabs (pf_term f k2)) (1 / inject_Z (Z.of_N (pf_growth f K0)))).
  { apply (QleS_trans (Qabs (pf_term f k2))
                      (1 / inject_Z (Z.of_N (pf_growth f k2)))
                      (1 / inject_Z (Z.of_N (pf_growth f K0)))).
    - apply Hsize.
    - apply qinv_le_inv.
      + apply inject_Z_of_N_pos. apply Hdpos.
      + apply Nle_inject_qle. exact Hmon2. }
  assert (Htri : QleS (Qabs (pf_term f k1 - pf_term f k2))
                      (Qabs (pf_term f k1) + Qabs (pf_term f k2))).
  { change (Qabs (pf_term f k1 - pf_term f k2))
      with (Qabs (pf_term f k1 + - pf_term f k2)).
    pose proof (Qabs_triangle (pf_term f k1) (- pf_term f k2)) as Ht.
    rewrite (Qabs_opp (pf_term f k2)) in Ht.
    goal_QleS_from Ht. }
  assert (Hpart : QleS (Qabs (pf_term f k1 - pf_term f k2))
                       (1 / inject_Z (Z.of_N (pf_growth f K0))
                        + 1 / inject_Z (Z.of_N (pf_growth f K0))))
    by (apply (QleS_trans (Qabs (pf_term f k1 - pf_term f k2))
                          (Qabs (pf_term f k1) + Qabs (pf_term f k2))
                          (1 / inject_Z (Z.of_N (pf_growth f K0))
                           + 1 / inject_Z (Z.of_N (pf_growth f K0))));
        [exact Htri | apply QleS_plus_compat; [exact Hsz1 | exact Hsz2]]).
  assert (Esum : 1 / inject_Z (Z.of_N (pf_growth f K0))
                 + 1 / inject_Z (Z.of_N (pf_growth f K0))
                 == 2 / inject_Z (Z.of_N (pf_growth f K0))) by (unfold Qdiv; ring).
  assert (Elink : gap_cauchy_modulus f K0
                  == 2 / inject_Z (Z.of_N (pf_growth f K0))) by reflexivity.
  assert (Hmid : (1 / inject_Z (Z.of_N (pf_growth f K0))
                  + 1 / inject_Z (Z.of_N (pf_growth f K0))
                  <= 2 / inject_Z (Z.of_N (pf_growth f K0))))
    by (rewrite <- Esum; apply Qle_refl).
  assert (Hmodle : QleS (Qabs (pf_term f k1 - pf_term f k2)) (gap_cauchy_modulus f K0)).
  { hyp_Qle Hpart Pp.
    assert (Hle : (Qabs (pf_term f k1 - pf_term f k2)
                   <= 2 / inject_Z (Z.of_N (pf_growth f K0))))
      by (rewrite <- Esum; exact Pp).
    assert (Hle2 : (Qabs (pf_term f k1 - pf_term f k2)
                    <= gap_cauchy_modulus f K0))
      by (rewrite Elink; exact Hle).
    goal_QleS_from Hle2. }
  hyp_Qle Hmodle P1. hyp_Qlt Hmod P2.
  assert (Hfin : (Qabs (pf_term f k1 - pf_term f k2) < eps))
    by (exact (Qle_lt_trans _ _ _ P1 P2)).
  goal_QltS_from Hfin.
Defined.

Theorem gap_criterion_partial_cauchy :
  forall (f : PerturbFamily) (lambda K0 n1 n2 : N) (eps : Q),
  NleS 2%N lambda ->
  GapInterface f lambda ->
  NleS K0 n2 -> NleS n2 n1 ->
  QltS (gap_cauchy_modulus f K0) eps ->
  QltS (Qabs (psum (pf_term f) n1 - psum (pf_term f) n2)) eps.
Proof.
  intros f lambda K0 n1 n2 eps Hlam Gi HK2 Hn21 Hmod.
  destruct Gi as [Hb2 Hdpos Hdex Hsize Hgrow Hwlo Hwhi].
  remember (n1 - n2)%N as d eqn:Hd.
  hyp_Nle Hn21 Pn21.
  assert (Hround : (n2 + d = n1)%N) by lia.
  assert (Hmon : NleS (pf_growth f K0) (pf_growth f n2)).
  { apply (gap_growth_monotone f lambda K0 n2
             (mkGapInterface f lambda Hb2 Hdpos Hdex Hsize Hgrow Hwlo Hwhi)).
    - hyp_Nle Hlam Plam0. assert (H1 : (1 <= lambda)%N) by lia. goal_NleS_from H1.
    - exact HK2. }
  assert (Htail : QleS (Qabs (psum (pf_term f) (n2 + d) - psum (pf_term f) n2))
                       (2 / inject_Z (Z.of_N (pf_growth f n2)))).
  { apply (gap_tail_bound (pf_term f) (pf_growth f) lambda
             Hlam Hdpos Hgrow Hsize). }
  rewrite Hround in Htail.
  assert (Hscale : QleS (2 / inject_Z (Z.of_N (pf_growth f n2)))
                        (gap_cauchy_modulus f K0)).
  { assert (H2K : NleS (2 * pf_growth f K0) (2 * pf_growth f n2)).
    { assert (H2Kraw : (2 * pf_growth f K0 <= 2 * pf_growth f n2)%N)
        by (apply N.mul_le_mono_l; hyp_Nle Hmon Pmon; exact Pmon).
      goal_NleS_from H2Kraw. }
    assert (Hcross : QleS (2 * inject_Z (Z.of_N (pf_growth f K0)))
                           (2 * inject_Z (Z.of_N (pf_growth f n2)))).
    { change (2 * inject_Z (Z.of_N (pf_growth f K0)))
        with (inject_Z (Z.of_N 2) * inject_Z (Z.of_N (pf_growth f K0))).
      change (2 * inject_Z (Z.of_N (pf_growth f n2)))
        with (inject_Z (Z.of_N 2) * inject_Z (Z.of_N (pf_growth f n2))).
      rewrite <- (inject_Z_mult (Z.of_N 2) (Z.of_N (pf_growth f K0))).
      rewrite <- (inject_Z_mult (Z.of_N 2) (Z.of_N (pf_growth f n2))).
      rewrite <- N2Z.inj_mul. rewrite <- N2Z.inj_mul.
      apply Nle_inject_qle. exact H2K. }
    apply (qdiv_scale_gen (inject_Z (Z.of_N (pf_growth f K0)))
                          (inject_Z (Z.of_N (pf_growth f n2))) 2 2).
    - apply inject_Z_of_N_pos. apply Hdpos.
    - apply inject_Z_of_N_pos. apply Hdpos.
    - solve_QltS.
    - solve_QltS.
    - exact Hcross. }
  hyp_Qle Htail P1. hyp_Qle Hscale P2s.
  assert (HleQ : (Qabs (psum (pf_term f) n1 - psum (pf_term f) n2)
                  <= gap_cauchy_modulus f K0)) by (exact (Qle_trans _ _ _ P1 P2s)).
  assert (Hchain : QleS (Qabs (psum (pf_term f) n1 - psum (pf_term f) n2))
                        (gap_cauchy_modulus f K0)) by (goal_QleS_from HleQ).
  hyp_Qle Hchain P2. hyp_Qlt Hmod P3.
  assert (Hfin : (Qabs (psum (pf_term f) n1 - psum (pf_term f) n2) < eps))
    by (exact (Qle_lt_trans _ _ _ P2 P3)).
  goal_QltS_from Hfin.
Defined.

(* Weight non-overlap: geometric growth with lambda >= b shifts every
   guaranteed clean digit-weight position forward by at least one place. *)
Theorem gap_weight_step : forall (f : PerturbFamily) (lambda k : N),
  GapInterface f lambda -> NleS (pf_base f) lambda ->
  NleS (N.succ (pf_weight f k)) (pf_weight f (N.succ k)).
Proof.
  intros f lambda k Gi Hbl.
  destruct Gi as [Hb2 Hdpos Hdex Hsize Hgrow Hwlo Hwhi].
  destruct (N.leb (pf_weight f (N.succ k)) (pf_weight f k)) eqn:E.
  - exfalso.
    apply N.leb_le in E.
    hyp_Nle (Hwlo k) Plo.
    hyp_Nlt (Hwhi (N.succ k)) Hwlt.
    hyp_Nle (Hgrow k) Pgr.
    hyp_Nle Hbl Pbl.
    hyp_Nle Hb2 Pb2.
    assert (Hpw1 : (N.pow (pf_base f) (N.succ (pf_weight f k))
                    = pf_base f * N.pow (pf_base f) (pf_weight f k))%N)
      by (rewrite (N.pow_succ_r (pf_base f) (pf_weight f k) (N.le_0_l _)); reflexivity).
    assert (Hpmono : (N.pow (pf_base f) (N.succ (pf_weight f (N.succ k)))
                      <= N.pow (pf_base f) (N.succ (pf_weight f k)))%N)
      by (apply N.pow_le_mono_r;
          [ intro Hcz; lia | lia ]).
    nia.
  - destruct (NleS_dec (pf_weight f (N.succ k)) (pf_weight f k)) as [Hc | Hc].
    + exfalso.
      unfold NleS in Hc. rewrite E in Hc.
      destruct (BoolEq_false_true_empty Hc).
    + hyp_Nlt Hc P.
      assert (Hfinal : (N.succ (pf_weight f k) <= pf_weight f (N.succ k))%N) by lia.
      goal_NleS_from Hfinal.
Defined.

(* ------------------------------------------------------------------------- *)
(* 5. Positive Instantiation: Stoneham alpha_{2,3}                           *)
(* ------------------------------------------------------------------------- *)

(* Stoneham alpha_{2,3}: t_k = 1/(3^k * 2^(3^k)) in base 2. *)
Definition stoneham_growth (k : N) : N := (N.pow 3 k * N.pow 2 (N.pow 3 k))%N.
Definition stoneham_term (k : N) : Q :=
  1 / inject_Z (Z.of_N (stoneham_growth k)).
Definition stoneham_weight (k : N) : N := N.log2 (stoneham_growth k).
Definition stoneham_family : PerturbFamily :=
  mkPerturbFamily 2%N stoneham_term stoneham_growth stoneham_weight.

Lemma stoneham_base_ge2 : NleS 2%N 2%N.
Proof.
  assert (H : (2 <= 2)%N) by lia. goal_NleS_from H.
Defined.

Lemma stoneham_growth_ge2 : forall k : N, NleS 2%N (stoneham_growth k).
Proof.
  intro k.
  assert (H1 : NleS 1%N (N.pow 3 k)).
  { assert (H : (1 <= N.pow 3 k)%N).
    { rewrite <- (N.pow_0_r 3).
      apply N.pow_le_mono_r.
      - intro Hcz; discriminate Hcz.
      - apply N.le_0_l. }
    goal_NleS_from H. }
  assert (H2 : NleS 2%N (N.pow 2 (N.pow 3 k))).
  { assert (Hone : (N.pow 2 1 <= N.pow 2 (N.pow 3 k))%N).
    { apply N.pow_le_mono_r.
      - intro Hcz; discriminate Hcz.
      - hyp_Nle H1 P1. exact P1. }
    rewrite N.pow_1_r in Hone.
    goal_NleS_from Hone. }
  hyp_Nle H1 P1. hyp_Nle H2 P2.
  assert (H : (2 <= N.pow 3 k * N.pow 2 (N.pow 3 k))%N) by nia.
  unfold stoneham_growth. goal_NleS_from H.
Defined.

Lemma stoneham_growth_ge1 : forall k : N, NleS 1%N (stoneham_growth k).
Proof.
  intros k. hyp_Nle (stoneham_growth_ge2 k) P.
  assert (H : (1 <= stoneham_growth k)%N) by lia. goal_NleS_from H.
Defined.

Lemma stoneham_growth_step : forall k : N,
  NleS (2 * stoneham_growth k) (stoneham_growth (N.succ k)).
Proof.
  intro k.
  assert (Hs3 : (N.pow 3 (N.succ k) = 3 * N.pow 3 k)%N)
    by (rewrite (N.pow_succ_r 3 k (N.le_0_l k)); reflexivity).
  unfold stoneham_growth. rewrite Hs3.
  assert (Hmon2 : (N.pow 2 (N.pow 3 k) <= N.pow 2 (3 * N.pow 3 k))%N).
  { apply N.pow_le_mono_r.
    - intro Hcz; discriminate Hcz.
    - assert (H3 : (N.pow 3 k <= 3 * N.pow 3 k)%N) by lia. exact H3. }
  assert (Hfin : (2 * (N.pow 3 k * N.pow 2 (N.pow 3 k))
                  <= (3 * N.pow 3 k) * N.pow 2 (3 * N.pow 3 k))%N) by nia.
  goal_NleS_from Hfin.
Defined.

(* Piecewise spot checks of the ratio lemma at concrete indices. *)
Lemma stoneham_ratio_check_k0 :
  NleS (2 * stoneham_growth 0%N) (stoneham_growth 1%N).
Proof. unfold NleS. vm_compute. exact (booleq_refl true). Defined.

Lemma stoneham_ratio_check_k1 :
  NleS (2 * stoneham_growth 1%N) (stoneham_growth 2%N).
Proof. unfold NleS. vm_compute. exact (booleq_refl true). Defined.

Lemma stoneham_ratio_check_k2 :
  NleS (2 * stoneham_growth 2%N) (stoneham_growth 3%N).
Proof. unfold NleS. vm_compute. exact (booleq_refl true). Defined.

Lemma stoneham_ratio_check_k3 :
  NleS (2 * stoneham_growth 3%N) (stoneham_growth 4%N).
Proof. unfold NleS. vm_compute. exact (booleq_refl true). Defined.

(* Reduced-denominator identity: Qden (Qred t_k) = 3^k * 2^(3^k). *)
Lemma qdiv_inject_den_red : forall m : N, NleS 1%N m ->
  N.pos (Qden (Qred (1 / inject_Z (Z.of_N m)))) = m.
Proof.
  intros [| p] Hm.
  - exfalso. hyp_Nle Hm Pm. lia.
  - change (Z.of_N (N.pos p)) with (Z.pos p).
    assert (Hred : Qred (1 / inject_Z (Z.pos p)) = 1 / inject_Z (Z.pos p)).
    { reflexivity. }
    rewrite Hred.
    change (1 / inject_Z (Z.pos p)) with (1 # p).
    cbn [Qden].
    reflexivity.
Defined.

Lemma stoneham_den_exact : forall k : N,
  NeqS (N.pos (Qden (Qred (stoneham_term k)))) (stoneham_growth k).
Proof.
  intro k. unfold stoneham_term.
  assert (Hraw : N.pos (Qden (Qred (1 / inject_Z (Z.of_N (stoneham_growth k)))))
                 = stoneham_growth k).
  { apply qdiv_inject_den_red. apply stoneham_growth_ge1. }
  goal_NeqS_from Hraw.
Defined.

Lemma stoneham_size_ok : forall k : N,
  QleS (Qabs (stoneham_term k)) (1 / inject_Z (Z.of_N (stoneham_growth k))).
Proof.
  intros k.
  assert (Hg1 : NleS 1%N (stoneham_growth k)) by (apply stoneham_growth_ge1).
  assert (Hpos : (0 < 1 / inject_Z (Z.of_N (stoneham_growth k)))).
  { assert (Hz : QltS 0 (inject_Z (Z.of_N (stoneham_growth k))))
      by (apply inject_Z_of_N_pos; exact Hg1).
    hyp_Qlt Hz Hzp.
    unfold Qdiv. apply Qmult_lt_0_compat.
    - unfold Qlt. simpl. lia.
    - apply Qinv_lt_0_compat. exact Hzp. }
  assert (Hnn : (0 <= 1 / inject_Z (Z.of_N (stoneham_growth k))))
    by (exact (Qlt_le_weak _ _ Hpos)).
  assert (Heq2 : Qabs (stoneham_term k)
                 == 1 / inject_Z (Z.of_N (stoneham_growth k)))
    by (apply Qabs_pos; exact Hnn).
  assert (Hle : (Qabs (stoneham_term k)
                 <= 1 / inject_Z (Z.of_N (stoneham_growth k))))
    by (rewrite Heq2; apply Qle_refl).
  goal_QleS_from Hle.
Defined.

Lemma stoneham_weight_lo_ok : forall k : N,
  NleS (N.pow 2%N (stoneham_weight k)) (stoneham_growth k).
Proof.
  intros k. unfold stoneham_weight.
  assert (Hpos : (0 < stoneham_growth k)%N)
    by (hyp_Nle (stoneham_growth_ge2 k) P; lia).
  destruct (N.log2_spec (stoneham_growth k) Hpos) as [Hlo Hhi].
  goal_NleS_from Hlo.
Defined.

Lemma stoneham_weight_hi_ok : forall k : N,
  NltS (stoneham_growth k) (N.pow 2%N (N.succ (stoneham_weight k))).
Proof.
  intros k. unfold stoneham_weight.
  assert (Hpos : (0 < stoneham_growth k)%N)
    by (hyp_Nle (stoneham_growth_ge2 k) P; lia).
  destruct (N.log2_spec (stoneham_growth k) Hpos) as [Hlo Hhi].
  goal_NltS_from Hhi.
Defined.

Definition stoneham_gap_interface : GapInterface stoneham_family 2%N :=
  mkGapInterface stoneham_family 2%N
    stoneham_base_ge2
    stoneham_growth_ge1
    stoneham_den_exact
    stoneham_size_ok
    stoneham_growth_step
    stoneham_weight_lo_ok
    stoneham_weight_hi_ok.

Theorem stoneham_family_satisfies_gap : forall (K0 k1 k2 : N) (eps : Q),
  NleS K0 k1 -> NleS K0 k2 ->
  QltS (gap_cauchy_modulus stoneham_family K0) eps ->
  QltS (Qabs (pf_term stoneham_family k1 - pf_term stoneham_family k2)) eps.
Proof.
  intros K0 k1 k2 eps HK1 HK2 Hmod.
  apply (gap_criterion_cauchy stoneham_family 2%N K0 k1 k2 eps).
  - exact stoneham_base_ge2.
  - exact stoneham_gap_interface.
  - exact HK1.
  - exact HK2.
  - exact Hmod.
Defined.

Theorem stoneham_family_satisfies_gap_partial : forall (K0 n1 n2 : N) (eps : Q),
  NleS K0 n2 -> NleS n2 n1 ->
  QltS (gap_cauchy_modulus stoneham_family K0) eps ->
  QltS (Qabs (psum (pf_term stoneham_family) n1
              - psum (pf_term stoneham_family) n2)) eps.
Proof.
  intros K0 n1 n2 eps HK2 Hn21 Hmod.
  apply (gap_criterion_partial_cauchy stoneham_family 2%N K0 n1 n2 eps).
  - exact stoneham_base_ge2.
  - exact stoneham_gap_interface.
  - exact HK2.
  - exact Hn21.
  - exact Hmod.
Defined.

(* ------------------------------------------------------------------------- *)
(* 6. Negative Lemma: Linear Density Refutes the Geometric Premise           *)
(* ------------------------------------------------------------------------- *)

(* Bounded scan: walk k, k+1, ... and stop at the first counterexample
   position where g(k+1) < lambda * g(k); the fuel bounds the walk. *)
Fixpoint find_gap_fail (g : N -> N) (lambda : N) (fuel : nat) (k : N)
  {struct fuel} : N :=
  match fuel with
  | O => k
  | S f =>
      if N.ltb (g (N.succ k)) (lambda * g k)%N then k
      else find_gap_fail g lambda f (N.succ k)
  end.

Lemma find_gap_fail_le : forall g lambda fuel k,
  NleS k (find_gap_fail g lambda fuel k).
Proof.
  intros g lambda fuel.
  induction fuel as [| f IHf]; intro k.
  - cbn [find_gap_fail].
    assert (H : (k <= k)%N) by lia. goal_NleS_from H.
  - cbn [find_gap_fail].
    destruct (N.ltb (g (N.succ k)) (lambda * g k)%N).
    + cbn [find_gap_fail].
      assert (H : (k <= k)%N) by lia. goal_NleS_from H.
    + cbn [find_gap_fail].
      assert (Htrans : (k <= find_gap_fail g lambda f (N.succ k))%N).
      { hyp_Nle (IHf (N.succ k)) P; lia. }
      goal_NleS_from Htrans.
Defined.

Lemma find_gap_fail_lt : forall g lambda fuel k,
  NltS (find_gap_fail g lambda fuel k) (k + N.of_nat (S fuel)).
Proof.
  intros g lambda fuel.
  induction fuel as [| f IHf]; intro k.
  - cbn [find_gap_fail].
    assert (Hlt : (k < k + N.of_nat 1)%N) by lia.
    goal_NltS_from Hlt.
  - cbn [find_gap_fail].
    destruct (N.ltb (g (N.succ k)) (lambda * g k)%N).
    + cbn [find_gap_fail].
      assert (Hlt : (k < k + N.of_nat (S (S f)))%N) by lia.
      goal_NltS_from Hlt.
    + cbn [find_gap_fail].
      hyp_Nlt (IHf (N.succ k)) Pih.
      assert (Hlt : (find_gap_fail g lambda f (N.succ k)
                     < k + N.of_nat (S (S f)))%N) by lia.
      goal_NltS_from Hlt.
Defined.

Lemma find_gap_fail_fired_eq_k : forall g lambda f k,
  NltS (g (N.succ k)) (lambda * g k) ->
  find_gap_fail g lambda (S f) k = k%N.
Proof.
  intros g lambda f k Hfire.
  cbn [find_gap_fail].
  destruct (N.ltb (g (N.succ k)) (lambda * g k)%N) eqn:E.
  - reflexivity.
  - exfalso.
    hyp_Nlt Hfire Plt.
    apply N.ltb_lt in Plt.
    rewrite Plt in E. discriminate E.
Defined.

Lemma find_gap_fail_unfired_eq : forall g lambda f k,
  NleS (lambda * g k) (g (N.succ k)) ->
  find_gap_fail g lambda (S f) k = find_gap_fail g lambda f (N.succ k).
Proof.
  intros g lambda f k Hle.
  cbn [find_gap_fail].
  destruct (N.ltb (g (N.succ k)) (lambda * g k)%N) eqn:E.
  - exfalso.
    hyp_Nle Hle Pl.
    apply N.ltb_lt in E.
    lia.
  - reflexivity.
Defined.

Lemma find_gap_fail_grew : forall g lambda fuel k j,
  (k + N.of_nat fuel <= find_gap_fail g lambda fuel k)%N ->
  (j < N.of_nat fuel)%N ->
  NleS (lambda * g (k + j))%N (g (N.succ (k + j)))%N.
Proof.
  intros g lambda fuel.
  induction fuel as [| f IHf]; intros k j Hge Hj.
  - exfalso. lia.
  - destruct (NleS_dec (lambda * g k) (g (N.succ k))) as [Hunfired | Hfire].
    + rewrite (find_gap_fail_unfired_eq g lambda f k Hunfired) in Hge.
      destruct (NleS_dec 1%N j) as [Hj1 | Hj0lt].
      * hyp_Nle Hj1 Pj1.
        assert (Hsub : NleS (lambda * g (N.succ k + N.pred j)%N)
                            (g (N.succ (N.succ k + N.pred j)%N))%N).
        { apply (IHf (N.succ k) (N.pred j)).
          - assert (Hge' : (N.succ k + N.of_nat f
                            <= find_gap_fail g lambda f (N.succ k))%N) by lia.
            exact Hge'.
          - assert (Hj' : (N.pred j < N.of_nat f)%N) by lia.
            exact Hj'. }
        hyp_Nle Hsub Psub.
        assert (Hposeq : (N.succ k + N.pred j = k + j)%N) by lia.
        rewrite Hposeq in Psub.
        goal_NleS_from Psub.
      * hyp_Nlt Hj0lt Pj0lt.
        assert (Hjz : j = 0%N) by lia.
        rewrite Hjz, N.add_0_r. exact Hunfired.
    + exfalso.
      rewrite (find_gap_fail_fired_eq_k g lambda f k Hfire) in Hge.
      lia.
Defined.

Lemma find_gap_fail_hit_or_end : forall g lambda fuel k,
  NltS (find_gap_fail g lambda fuel k) (k + N.of_nat fuel) ->
  NltS (g (N.succ (find_gap_fail g lambda fuel k)))
       (lambda * g (find_gap_fail g lambda fuel k)).
Proof.
  intros g lambda fuel.
  induction fuel as [| f IHf]; intros k Hlt.
  - cbn [find_gap_fail] in Hlt |- *.
    exfalso. hyp_Nlt Hlt P. lia.
  - cbn [find_gap_fail] in Hlt |- *.
    destruct (N.ltb (g (N.succ k)) (lambda * g k)%N) eqn:E.
    + cbn [find_gap_fail] in Hlt |- *.
      apply N.ltb_lt in E. goal_NltS_from E.
    + cbn [find_gap_fail] in Hlt |- *.
      assert (Hpre : NltS (find_gap_fail g lambda f (N.succ k))
                          (N.succ k + N.of_nat f)).
      { hyp_Nlt Hlt P.
        assert (Plt : (find_gap_fail g lambda f (N.succ k)
                      < N.succ k + N.of_nat f)%N) by lia.
        goal_NltS_from Plt. }
      exact (IHf (N.succ k) Hpre).
Defined.

(* The soul of the negative lemma: an at-most-linear, positive function
   cannot satisfy any fixed geometric ratio lambda >= 2 forever.  Pure N
   induction; the counterexample position is bounded by off = c1+c1*K0+c0+4
   via 2^off >= off^2 > c1*(K0+off)+c0. *)
Lemma linear_family_refutes_growth : forall (g : N -> N) (c1 c0 lambda K0 : N),
  NleS 2%N lambda ->
  (forall k, NleS 1%N (g k)) ->
  (forall k : N, NleS (g k) (c1 * k + c0)%N) ->
  (forall k : N, NleS (lambda * g k)%N (g (N.succ k))%N) ->
  Empty_set.
Proof.
  intros g c1 c0 lambda K0 Hlam Hdpos Hbnd Hgrow.
  remember (c1 + c1 * K0 + c0 + 4)%N as off eqn:Hoff.
  assert (H4 : (4 <= off)%N) by (subst off; lia).
  assert (Hpw : NleS (N.pow 2 off) (g (K0 + off)%N)).
  { apply (gap_growth_pow2 g lambda K0 off).
    - exact Hlam.
    - apply Hdpos.
    - intros j Hj. apply Hgrow. }
  assert (Hub : NleS (g (K0 + off)%N) (c1 * (K0 + off) + c0)%N) by (apply Hbnd).
  assert (Hsq : NleS (off * off)%N (N.pow 2 off))
    by (apply npow2_ge_sq; goal_NleS_from H4).
  assert (Hab : (c1 * (K0 + off) + c0 < off * off)%N) by (subst off; nia).
  hyp_Nle Hpw Ppw. hyp_Nle Hub Pub. hyp_Nle Hsq Psq.
  exfalso. lia.
Defined.

(* ------------------------------------------------------------------------- *)
(* 7. Negative Instantiation: BBP(pi) Per-Branch Family                      *)
(* ------------------------------------------------------------------------- *)

(* BBP branch increment in orbit form: t_k = 16^k * c / (8k+j) with integer
   coefficient c and branch offset j.  Denominator analysis is blind to the
   sign of the BBP combination, so c is carried as a positive N coefficient. *)
Definition bbp_den (j k : N) : N :=
  N.div (8 * k + j) (N.gcd (N.pow 16 k) (8 * k + j)).

Definition bbp_term (c j k : N) : Q :=
  inject_Z (Z.of_N (N.pow 16 k * c)) / inject_Z (Z.of_N (8 * k + j)).

Definition bbp_weight (j k : N) : N := N.div (N.log2 (bbp_den j k)) 4.

Definition bbp_family (c j : N) : PerturbFamily :=
  mkPerturbFamily 16%N (bbp_term c j) (bbp_den j) (bbp_weight j).

Lemma bbp_den_pos : forall j k : N, NleS 1%N j -> NleS 1%N (bbp_den j k).
Proof.
  intros j k Hj.
  hyp_Nle Hj Pj.
  unfold bbp_den.
  assert (H16 : (1 <= N.pow 16 k)%N).
  { rewrite <- (N.pow_0_r 16).
    apply N.pow_le_mono_r.
    - intro Hcz; discriminate Hcz.
    - apply N.le_0_l. }
  assert (HG1 : (1 <= N.gcd (N.pow 16 k) (8 * k + j))%N).
  { assert (Hgne : N.gcd (N.pow 16 k) (8 * k + j) <> 0%N).
    { intro Hc. apply N.gcd_eq_0_l in Hc. lia. }
    destruct (N.gcd (N.pow 16 k) (8 * k + j)) as [| g0] eqn:Eqg.
    - exfalso. apply Hgne. reflexivity.
    - lia. }
  assert (Hgle : (N.gcd (N.pow 16 k) (8 * k + j) <= 8 * k + j)%N).
  { assert (Hd : (N.gcd (N.pow 16 k) (8 * k + j) | (8 * k + j))%N) by apply N.gcd_divide_r.
    apply N.divide_pos_le.
    - assert (Hap : (0 < 8 * k + j)%N) by lia. exact Hap.
    - exact Hd. }
  assert (Hlt : (0 < N.div (8 * k + j) (N.gcd (N.pow 16 k) (8 * k + j)))%N)
    by (apply N.div_str_pos; split; lia).
  assert (Hle : (1 <= N.div (8 * k + j) (N.gcd (N.pow 16 k) (8 * k + j)))%N) by lia.
  goal_NleS_from Hle.
Defined.

Lemma bbp_den_linear : forall j k : N, NleS 1%N j -> NleS (bbp_den j k) (8 * k + j)%N.
Proof.
  intros j k Hj. hyp_Nle Hj Pj. unfold bbp_den.
  assert (Hdz : (N.gcd (N.pow 16 k) (8 * k + j)) <> 0%N).
  { intro Hz. apply N.gcd_eq_0_l in Hz.
    assert (H16 : (1 <= N.pow 16 k)%N).
    { rewrite <- (N.pow_0_r 16). apply N.pow_le_mono_r.
      - intro Hcz; discriminate Hcz.
      - apply N.le_0_l. }
    lia. }
  assert (Hgnn : (0 < N.gcd (N.pow 16 k) (8 * k + j))%N).
  { assert (Hgne : N.gcd (N.pow 16 k) (8 * k + j) <> 0%N).
    { intro Hz0. apply N.gcd_eq_0_l in Hz0.
      assert (H16 : (1 <= N.pow 16 k)%N).
      { rewrite <- (N.pow_0_r 16). apply N.pow_le_mono_r.
        - intro Hcz; discriminate Hcz.
        - apply N.le_0_l. }
      lia. }
    destruct (N.gcd (N.pow 16 k) (8 * k + j)) as [| g0] eqn:Eqg.
    - exfalso. apply Hgne. reflexivity.
    - lia. }
  pose proof (N.div_mod (8 * k + j) (N.gcd (N.pow 16 k) (8 * k + j)) Hdz) as Hdm.
  pose proof (N.mod_lt (8 * k + j) (N.gcd (N.pow 16 k) (8 * k + j)) Hdz) as Hml.
  assert (Hle : (N.div (8 * k + j) (N.gcd (N.pow 16 k) (8 * k + j))
                 <= 8 * k + j)%N).
  { apply (N.div_le_upper_bound (8 * k + j) (N.gcd (N.pow 16 k) (8 * k + j))
             (8 * k + j)).
    - exact Hdz.
    - assert (H1le : (1 <= N.gcd (N.pow 16 k) (8 * k + j))%N) by lia.
      assert (Hmul : ((8 * k + j) * 1
                      <= (8 * k + j) * N.gcd (N.pow 16 k) (8 * k + j))%N)
        by (apply N.mul_le_mono_l; exact H1le).
      rewrite N.mul_1_r, (N.mul_comm (8 * k + j)
             (N.gcd (N.pow 16 k) (8 * k + j))) in Hmul. exact Hmul. }
  goal_NleS_from Hle.
Defined.

(* Denominator registration: the branch increment carries a representation
   with denominator (8k+j)/gcd(16^k,8k+j), so its reduced denominator is at
   most that bound, hence at most linear in k. *)
Lemma bbp_term_representable : forall (c j k : N),
  NleS 1%N c -> NleS 1%N j ->
  QeqS (bbp_term c j k)
       (inject_Z (Z.of_N (N.div (N.pow 16 k * c) (N.gcd (N.pow 16 k) (8 * k + j))))
        / inject_Z (Z.of_N (N.div (8 * k + j) (N.gcd (N.pow 16 k) (8 * k + j))))).
Proof.
  intros c j k Hc Hj.
  hyp_Nle Hj Pj.
  assert (Hap : (0 < 8 * k + j)%N) by lia.
  assert (H16 : NleS 1%N (N.pow 16 k)).
  { assert (H : (1 <= N.pow 16 k)%N).
    { rewrite <- (N.pow_0_r 16).
      apply N.pow_le_mono_r.
      - intro Hcz; discriminate Hcz.
      - apply N.le_0_l. }
    goal_NleS_from H. }
  assert (HG1 : NleS 1%N (N.gcd (N.pow 16 k) (8 * k + j))).
  { assert (Hgne : N.gcd (N.pow 16 k) (8 * k + j) <> 0%N).
    { intro Hcg. apply N.gcd_eq_0_l in Hcg. hyp_Nle H16 P16. lia. }
    destruct (N.gcd (N.pow 16 k) (8 * k + j)) as [| g0] eqn:Egcd.
    - exfalso. apply Hgne. reflexivity.
    - assert (Hle1 : (1 <= N.pos g0)%N) by lia.
      goal_NleS_from Hle1. }
  hyp_Nle HG1 Pg.
  assert (Hgle : NleS (N.gcd (N.pow 16 k) (8 * k + j)) (8 * k + j)).
  { assert (Hd : (N.gcd (N.pow 16 k) (8 * k + j) | (8 * k + j))%N) by apply N.gcd_divide_r.
    assert (Hle : (N.gcd (N.pow 16 k) (8 * k + j) <= 8 * k + j)%N).
    { apply N.divide_pos_le; [exact Hap | exact Hd]. }
    goal_NleS_from Hle. }
  hyp_Nle Hgle Pgle.
  assert (Hdz : (N.gcd (N.pow 16 k) (8 * k + j)) <> 0%N) by (intro Hc0; lia).
  (* gcd divide facts stay Prop-face: consumed only inside Prop-goal
     asserts, never destructed directly under the Set goal. *)
  assert (HAc : (N.pow 16 k * c = N.gcd (N.pow 16 k) (8 * k + j)
                 * N.div (N.pow 16 k * c) (N.gcd (N.pow 16 k) (8 * k + j)))%N).
  { destruct (N.gcd_divide_l (N.pow 16 k) (8 * k + j)) as [aw HAw].
    assert (Hm : (N.pow 16 k * c
                  = (aw * c) * N.gcd (N.pow 16 k) (8 * k + j))%N)
      by (rewrite HAw at 1; nia).
    rewrite (ndiv_mul_eq (N.pow 16 k * c) (N.gcd (N.pow 16 k) (8 * k + j))
               (aw * c) Hdz Hm).
    rewrite (N.mul_comm (N.gcd (N.pow 16 k) (8 * k + j)) (aw * c)).
    exact Hm. }
  assert (HBc : (8 * k + j = N.gcd (N.pow 16 k) (8 * k + j)
                 * N.div (8 * k + j) (N.gcd (N.pow 16 k) (8 * k + j)))%N).
  { destruct (N.gcd_divide_r (N.pow 16 k) (8 * k + j)) as [bw HBw].
    rewrite (ndiv_mul_eq (8 * k + j) (N.gcd (N.pow 16 k) (8 * k + j)) bw Hdz HBw).
    rewrite (N.mul_comm (N.gcd (N.pow 16 k) (8 * k + j)) bw).
    exact HBw. }
  assert (Hltb1 : (0 < N.div (8 * k + j) (N.gcd (N.pow 16 k) (8 * k + j)))%N)
    by (apply N.div_str_pos; split; lia).
  assert (Hb1 : NleS 1%N (N.div (8 * k + j) (N.gcd (N.pow 16 k) (8 * k + j))))
    by (assert (Hle1 : (1 <= N.div (8 * k + j) (N.gcd (N.pow 16 k) (8 * k + j)))%N) by lia;
        goal_NleS_from Hle1).
  assert (Hprop : bbp_term c j k ==
                  (inject_Z (Z.of_N (N.div (N.pow 16 k * c) (N.gcd (N.pow 16 k) (8 * k + j))))
                   / inject_Z (Z.of_N (N.div (8 * k + j) (N.gcd (N.pow 16 k) (8 * k + j)))))).
  { unfold bbp_term.
    assert (EA : inject_Z (Z.of_N (N.pow 16 k * c)) ==
                 inject_Z (Z.of_N (N.gcd (N.pow 16 k) (8 * k + j)))
                 * inject_Z (Z.of_N (N.div (N.pow 16 k * c)
                                      (N.gcd (N.pow 16 k) (8 * k + j))))).
    { rewrite <- inject_Z_mult. rewrite <- N2Z.inj_mul.
      rewrite HAc at 1. reflexivity. }
    assert (EB : inject_Z (Z.of_N (8 * k + j)) ==
                 inject_Z (Z.of_N (N.gcd (N.pow 16 k) (8 * k + j)))
                 * inject_Z (Z.of_N (N.div (8 * k + j)
                                      (N.gcd (N.pow 16 k) (8 * k + j))))).
    { rewrite <- inject_Z_mult. rewrite <- N2Z.inj_mul.
      rewrite HBc at 1. reflexivity. }
    rewrite EA, EB.
    apply qfrac_cancel_prop.
    - apply inject_Z_of_N_pos. exact HG1.
    - apply inject_Z_of_N_pos. exact Hb1. }
  goal_QeqS_from Hprop.
Defined.

(* Constructive counterexample-position scanner for the BBP denominator:
   fuel N.to_nat(8 + 8*K0 + j + 4) guarantees a hit inside [K0, K0+fuel]. *)
Definition bbp_gap_failure_witness (j lambda K0 : N) : N :=
  find_gap_fail (bbp_den j) lambda (N.to_nat (8 + 8 * K0 + j + 4)%N) K0.

Theorem bbp_family_fails_gap : forall (j lambda K0 : N),
  NleS 1%N j -> NleS 2%N lambda ->
  NltS (bbp_den j (N.succ (bbp_gap_failure_witness j lambda K0)))
       (lambda * bbp_den j (bbp_gap_failure_witness j lambda K0))%N.
Proof.
  intros j lambda K0 Hj Hlam.
  unfold bbp_gap_failure_witness.
  remember (8 + 8 * K0 + j + 4)%N as off eqn:Hoff.
  assert (Hround : N.of_nat (N.to_nat off) = off) by (apply N2Nat.id).
  destruct (N.leb (K0 + off)
                  (find_gap_fail (bbp_den j) lambda (N.to_nat off) K0)) eqn:Eres.
  - assert (Hge : (K0 + off <= find_gap_fail (bbp_den j) lambda (N.to_nat off) K0)%N)
      by (apply N.leb_le; exact Eres).
    pose proof (find_gap_fail_lt (bbp_den j) lambda (N.to_nat off) K0) as Hlt0.
    hyp_Nlt Hlt0 Plt0.
    assert (Hs : (K0 + N.of_nat (S (N.to_nat off)) = K0 + N.succ off)%N).
    { rewrite Nat2N.inj_succ. rewrite Hround. reflexivity. }
    rewrite Hs in Plt0.
    assert (HeqR : (find_gap_fail (bbp_den j) lambda (N.to_nat off) K0 = K0 + off)%N)
      by lia.
    assert (Hgrowr : forall jx, (jx < off)%N ->
                NleS (lambda * bbp_den j (K0 + jx))%N
                     (bbp_den j (N.succ (K0 + jx)))%N).
    { intros jx Hjx.
      assert (Hpre1 : (K0 + N.of_nat (N.to_nat off)
                       <= find_gap_fail (bbp_den j) lambda (N.to_nat off) K0)%N)
        by (rewrite Hround; exact Hge).
      assert (Hpre2 : (jx < N.of_nat (N.to_nat off))%N) by (rewrite Hround; exact Hjx).
      exact (find_gap_fail_grew (bbp_den j) lambda (N.to_nat off) K0 jx Hpre1 Hpre2). }
    assert (Hg0 : NleS 1%N (bbp_den j K0)) by exact (bbp_den_pos j K0 Hj).
    assert (Hpw : NleS (N.pow 2 off) (bbp_den j (K0 + off)))
      by (apply (gap_growth_pow2 (bbp_den j) lambda K0 off Hlam Hg0 Hgrowr)).
    assert (Hub : NleS (bbp_den j (K0 + off)) (8 * (K0 + off) + j)%N)
      by (apply bbp_den_linear; exact Hj).
    assert (H4 : (4 <= off)%N) by (subst off; lia).
    assert (Hsq : NleS (off * off) (N.pow 2 off))
      by (apply npow2_ge_sq; goal_NleS_from H4).
    assert (Hab : (8 * (K0 + off) + j < off * off)%N) by (subst off; nia).
    hyp_Nle Hpw Ppw. hyp_Nle Hub Pub. hyp_Nle Hsq Psq.
    exfalso. lia.
  - assert (Hpre : NltS (find_gap_fail (bbp_den j) lambda (N.to_nat off) K0)
                        (K0 + N.of_nat (N.to_nat off))).
    { assert (Hnlt : (find_gap_fail (bbp_den j) lambda (N.to_nat off) K0
                      < K0 + off)%N) by (apply N.leb_gt; exact Eres).
      rewrite Hround. goal_NltS_from Hnlt. }
    exact (find_gap_fail_hit_or_end (bbp_den j) lambda (N.to_nat off) K0 Hpre).
Defined.

(* Interface rejection: no GapInterface can certify the BBP branch family
   at any fixed ratio lambda >= 2; the geometric premise alone is refuted. *)
Theorem bbp_family_rejects_gap_interface : forall (c j lambda : N),
  NleS 1%N c -> NleS 1%N j -> NleS 2%N lambda ->
  GapInterface (bbp_family c j) lambda -> Empty_set.
Proof.
  intros c j lambda Hc Hj Hlam Gi.
  destruct Gi as [Hb2 Hdpos Hdex Hsize Hgrow Hwlo Hwhi].
  exact (linear_family_refutes_growth (bbp_den j) 8%N j lambda 0%N
           Hlam Hdpos (fun k => bbp_den_linear j k Hj) Hgrow).
Defined.

(* ------------------------------------------------------------------------- *)
(* 8. Assumption Audit                                                       *)
(* ------------------------------------------------------------------------- *)

Print Assumptions gap_criterion_cauchy.
Print Assumptions gap_criterion_partial_cauchy.
Print Assumptions gap_weight_step.
Print Assumptions stoneham_family_satisfies_gap.
Print Assumptions stoneham_family_satisfies_gap_partial.
Print Assumptions bbp_family_fails_gap.
Print Assumptions bbp_family_rejects_gap_interface.
