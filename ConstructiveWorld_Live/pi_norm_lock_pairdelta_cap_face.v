(* Five-field header (landing compliance, batch SETCI-RSI-PRBATCH; content follows). *)
(* Mission. LOCK-GAP-5 pair-delta upper-cap certificate face (T-LOCK8-B3
   and B1 row-lock companion on the planb4_sl4_delta / planb4_g1_A,B
   carrier and the planb3_g1_calib 40-row frozen table):
   (A) Exact base-2 rational power scales pd_pow2Q_pos / pd_pow2Q_neg
       bridged to piu_mu_criterion.piu_mu_epos, plus rational max/min
       helpers pd_maxQ / pd_minQ with complete order characterizations.
   (B) Generic pair-delta upper-cap certificate layer (pure Z/Q algebra,
       Set-carried, zero axioms):
       - B1 row-lock theorems pd_row_lock_single / pd_row_lock_pair:
         nonvanishing consecutive determinants force (A n, B n) <> (0, 0);
       - Compatibility bridges pd_lin_dval_satisfies_Htri (for |a + b*x|)
         and pd_hom_dval_satisfies_Htri (for |a*x + b|) showing both
         rational valuation forms satisfy piu_mu_criterion nonnegativity
         (Hp) and triangle consistency (Htri) unconditionally via
         a*q + b*p = q*(a*x+b) - b*(q*x-p) and
         a*p + b*q = q*(a*x+b) - a*(q*x-p);
       - Exact Z elimination identities pd_elim_B_Z / pd_elim_A_Z, exact Q
         elimination identities pd_elim_B_Q / pd_elim_A_Q, and triangle
         bounds pd_elim_B_abs_Q / pd_elim_A_abs_Q for L(n) = A(n) + B(n)*x,
         plus rational approximation identity pd_lin_val_rat_eq;
       - Sharp denominator-exact pair lower bounds pd_pair_lb_B_exact,
         pd_pair_lb_A_exact, pd_pair_lb_min_exact (both abstract-dval and
         concrete pd_lin_val forms);
       - Headline T-LOCK8-B3 certificate pd_t_lock8_b3_pair_cap and
         abstract-dval form pd_t_lock8_b3_pair_cap_dval:
         from |delta(n)| >= 1 and |B k| <= 2^(sigma*k), proves
         2^(-sigma*(n+1)-1) <= max(|L n|, |L (S n)|), plus direct
         sl4-delta plug-in pd_t_lock8_b3_of_sl4_nz matching the exact
         S01_BaseRing.Id statement type of the in-tree planb4_sl4_delta_nz_k
         anchors, strict impossibility contrapositive pd_t_lock8_b3_cap_contra,
         and 2-adic valuation sharpened cap pd_t_lock8_b3_v2_sharp /
         pd_t_lock8_b3_v2_sharp_div;
       - Integrality ceiling (tau-channel dead-end) theorems: pointwise
         decay-exponent cap pd_tau_pointwise_cap / pd_tau_pointwise_cap_v2
         (tau*n <= sigma*(n+1)+1, sharpened by +v2(delta)), global
         integer ceiling pd_tau_le_sigma_ceiling (tau <= sigma via
         n = sigma + 2), global rational-base ceiling
         pd_tau_le_sigma_ceiling_Q (s <= r for arbitrary r, s > 1 via
         constructive Bernoulli pd_bernoulli_Q), and the Diophantine
         quotient twin pd_quot_det_eq / pd_quot_pair_lb_B /
         pd_quot_pair_cap_pow2 (2^(-sigma*(2n+1)-1) cap on |x + A/B|).
   (C) Exact ZZ2020 headroom and dead-end certificates consuming
       piu_zz_constants (piu_zzc_sigma, piu_zzc_tau, piu_zzc_ln2):
       algebraic base-invariance pd_headroom_base_invariant, 12-digit
       vm_compute brackets certifying tau/sigma in
       (0.163848329730, 0.163848329731) (< 1639/10000 < 1/6, 6*tau <
       sigma, 6*tau < sigma_eff_lock8), sigma_bit in (16, 17),
       tau_bit in (2, 3), sigma_bit - tau_bit > 14 bits/row, proving
       pure determinant integrality has zero binding force on tau.
   (D) Full 39-row vm_compute certificate battery on planb3_g1_A/B
       (n = 1..39 pairs, n = 1..40 rows): 39/39 delta <> 0, 39/39
       v2(delta) >= 10, 40/40 |B n| <= 2^(17*n), 40/40 |A n| <= 2^(18*n),
       39/40 |A n| <= 2^(17*n) with explicit n = 5 tension witness
       2^85 < |A 5| < 2^86, 39/39 strict denominator bounds, 40/40
       nonzero rows and nonzero B denominators, concrete sign/v2 spot
       pins (with sign-aware pd_v2 extending piu_zz_constants.zz_v2_pos
       to Zneg), reflected universal 39-row B3 theorem
       pd_fz_t_lock8_b3_all_1_39, universal 39-row quotient cap
       pd_fz_quot_pair_cap_all_1_39, 38-row B1 row-lock theorem
       pd_fz_row_lock_2_39, and total-carrier ab_def transport
       n = 1..5 via planb4_ab_Acal_1..6 / Bcal_1..6 (zero Laurent
       evaluation) plus rational x0 = 314159265/10^8 witness battery.
   (E) Uninhabited honesty anchor pd_lock_b2_sigeff_open_face (E-a) and
       three designed-red negative controls plus aggregate battery.
   Closure discipline: importing planb4_sl4_delta_anchor /
   danchor_recloth_full is intentionally omitted here to stay strictly on
   the slim main-tree closure (avoiding the 90-module
   planb4_calib_chain_build_n27..n40 dependency boulder);
   pd_t_lock8_b3_of_sl4_nz matches their exact nz_k statement shape so
   any downstream joint module plugs all 39 in-tree nz_k proofs straight
   into T-LOCK8-B3 with zero glue. *)
(* Dependencies. Stdlib Bool, PeanoNat, ZArith, QArith, Qabs, Qpower,
   Qfield, Lia, Lqa; local git-main modules: S01_BaseRing (Set-level
   Id/NatLe, Required without Import), piu_mu_criterion (piu_mu_QleT/
   QltT/QeqT/ZleT/NleT/and2/and3/epos), piu_zz_constants (piu_zzc_sigma,
   piu_zzc_tau, piu_zzc_ln2, zz_v2), planb3_g1_calib (frozen 40-row A/B
   tables), planb4_g1_ab_def (total A/B carrier and Acal/Bcal_1..6),
   planb4_sl4_skeleton (planb4_sl4_delta, planb4_sl4_delta_nz, sl4_ZneT).
   All dependencies reside on remote main and the pr1_reverify closure. *)
(* References. piu_mu_criterion.v:129-236 (linear-form criterion, Hcoef,
   Hval, Htri, piu_mu_epos); planb4_sl4_skeleton.v:64/:78 (planb4_sl4_delta,
   planb4_sl4_delta_nz); planb4_g1_ab_def.v:72/:74/:157-181 (A/B carrier
   and Acal/Bcal_1..6); planb3_g1_calib.v:14/:36/:83 (frozen tables and
   documented Hcoef@17 n=5 A-side tension); piu_zz_constants.v:73/:77/:102/
   :126/:146 (sigma, tau, ln2, mu_223, zz_v2_pos; note upstream zz_v2
   returns 0 on Zneg whereas pd_v2 handles both signs and agrees with
   zz_v2_pos on Zpos via pd_v2_pos_eq_zz); LOCK-GAP-5 / T-LOCK8-B3
   specification (pair-delta cap 2^(-sigma*(n+1)-1), tau <= sigma ceiling,
   headroom ratio ~0.1638, pure-integrality tau-channel dead-end).
   Shared canon SHARED-PI-NORM honesty anchor (E-a). *)
(* Constructivity. Born-clean: zero axioms, zero parameters, zero admits,
   zero classical imports, zero Prop-wrapped definitions. Every named face
   is Set-carried (S01_BaseRing.Id, piu_mu_QleT/QltT/QeqT/ZleT/NleT/and2/
   and3, sl4_ZneT, or transparent Q/Z/bool data). All proofs close
   transparently with Defined; every export audits Closed under the global
   context; rocqchk reports Axioms: <none>. Honest-content note (E-a
   anchor): B3 certifies the integrality ceiling and proves pure
   determinant integrality cannot improve the tau channel; the open
   forall-n nonvanishing gap (GAP-LOCK-3), the sigma_eff <= 11.5948608805
   growth gap (GAP-LOCK-2, registered uninhabited as
   pd_lock_b2_sigeff_open_face), dominance (GAP-LOCK-4), and mu <= 7.0932
   assembly (GAP-LOCK-8) are NOT claimed here. *)
(* Build. taskpolicy -c utility nice -n 10 coqc -native-compiler no -q
   -Q . "" pi_norm_lock_pairdelta_cap_face.v;
   taskpolicy -c utility nice -n 10 rocqchk -o -bytecode-compiler yes
   -Q . "" pi_norm_lock_pairdelta_cap_face. *)
(* Grading. C/M/T house rubric, inline before every Defined close:
   exact 153 graded faces (T:26 M:86 C:41; 153 Defined closes, 0 Qed),
   44 transparent data definitions/fixpoints, 197/197 Print Assumptions
   audited Closed under the global context. *)

From Stdlib Require Import Bool PeanoNat ZArith QArith Qabs Qpower Qfield Lia Lqa.
Require S01_BaseRing.
Require Import piu_mu_criterion.
Require Import piu_zz_constants.
Require Import planb3_g1_calib.
Require Import planb4_g1_ab_def.
Require Import planb4_sl4_skeleton.

Local Open Scope Q_scope.

(* ========================================================================= *)
(* Section 1. Exact base-2 rational power scales and rational max/min.       *)
(* ========================================================================= *)

Fixpoint pd_pow2_nat (k : nat) : positive :=
  match k with
  | O => 1%positive
  | S m => (2 * pd_pow2_nat m)%positive
  end.

Definition pd_pow2Q_pos (k : nat) : Q := (Zpos (pd_pow2_nat k) # 1).

Definition pd_pow2Q_neg (k : nat) : Q := (1 # pd_pow2_nat k).

Lemma pd_pow2_nat_Z : forall k : nat,
  Zpos (pd_pow2_nat k) = (2 ^ Z.of_nat k)%Z.
Proof.
  induction k as [| k IH].
  - reflexivity.
  - assert (Hs : Z.of_nat (S k) = Z.succ (Z.of_nat k)) by lia.
    rewrite Hs, (Z.pow_succ_r 2 (Z.of_nat k) ltac:(lia)).
    cbn [pd_pow2_nat]. rewrite Pos2Z.inj_mul, IH.
    change (Zpos 2) with 2%Z. reflexivity.
(* GRADE: M *) Defined.

Lemma pd_pow2_nat_add : forall a b : nat,
  pd_pow2_nat (a + b) = (pd_pow2_nat a * pd_pow2_nat b)%positive.
Proof.
  intros a b. induction a as [| a IH].
  - simpl. reflexivity.
  - cbn [pd_pow2_nat Nat.add]. rewrite IH. rewrite Pos.mul_assoc. reflexivity.
(* GRADE: M *) Defined.

Lemma pd_pow2_nat_S : forall k : nat,
  pd_pow2_nat (S k) = (2 * pd_pow2_nat k)%positive.
Proof.
  intro k. reflexivity.
(* GRADE: M *) Defined.

Lemma pd_pow2_nat_inj : forall u v : nat,
  pd_pow2_nat u = pd_pow2_nat v -> u = v.
Proof.
  induction u as [| u IH]; intros v H.
  - destruct v; [reflexivity | discriminate H].
  - destruct v as [| v]; [discriminate H |].
    simpl in H. injection H as H'.
    f_equal. exact (IH v H').
(* GRADE: M *) Defined.

Lemma pd_nat_lt_dec : forall a b : nat, (a < b)%nat \/ (b <= a)%nat.
Proof.
  intros a b. destruct (Nat.ltb a b) eqn:E.
  - left. apply Nat.ltb_lt. exact E.
  - right. apply Nat.ltb_ge. exact E.
(* GRADE: M *) Defined.

Lemma pd_Z_lt_dec : forall a b : Z, (a < b)%Z \/ (b <= a)%Z.
Proof.
  intros a b. destruct (Z.ltb a b) eqn:E.
  - left. apply Z.ltb_lt. exact E.
  - right. apply Z.ltb_ge. exact E.
(* GRADE: M *) Defined.

Lemma pd_pow2Q_pos_eq_epos : forall k : nat,
  piu_mu_QeqT (pd_pow2Q_pos k) (piu_mu_epos k).
Proof.
  intro k. apply piu_mu_QeqT_i.
  unfold pd_pow2Q_pos, piu_mu_epos, Qeq, inject_Z. cbn [Qnum Qden].
  rewrite pd_pow2_nat_Z. lia.
(* GRADE: M *) Defined.

Lemma pd_pow2Q_pos_gt0 : forall k : nat,
  piu_mu_QltT 0 (pd_pow2Q_pos k).
Proof.
  intro k. apply piu_mu_QltT_i.
  unfold pd_pow2Q_pos, Qlt. simpl. lia.
(* GRADE: M *) Defined.

Lemma pd_pow2Q_neg_gt0 : forall k : nat,
  piu_mu_QltT 0 (pd_pow2Q_neg k).
Proof.
  intro k. apply piu_mu_QltT_i.
  unfold pd_pow2Q_neg, Qlt. simpl. lia.
(* GRADE: M *) Defined.

Lemma pd_pow2Q_pos_add : forall a b : nat,
  piu_mu_QeqT (pd_pow2Q_pos (a + b)) (pd_pow2Q_pos a * pd_pow2Q_pos b).
Proof.
  intros a b. apply piu_mu_QeqT_i.
  unfold pd_pow2Q_pos, Qeq, Qmult. simpl.
  rewrite pd_pow2_nat_add, Pos2Z.inj_mul. lia.
(* GRADE: M *) Defined.

Lemma pd_pow2Q_neg_add : forall a b : nat,
  piu_mu_QeqT (pd_pow2Q_neg (a + b)) (pd_pow2Q_neg a * pd_pow2Q_neg b).
Proof.
  intros a b. apply piu_mu_QeqT_i.
  unfold pd_pow2Q_neg, Qeq, Qmult. simpl.
  rewrite pd_pow2_nat_add, Pos2Z.inj_mul. lia.
(* GRADE: M *) Defined.

Lemma pd_pow2Q_pos_mul_neg : forall k : nat,
  piu_mu_QeqT (pd_pow2Q_pos k * pd_pow2Q_neg k) (1 # 1).
Proof.
  intro k. apply piu_mu_QeqT_i.
  unfold pd_pow2Q_pos, pd_pow2Q_neg, Qeq, Qmult. simpl. lia.
(* GRADE: M *) Defined.

Lemma pd_pow2Q_pos_S : forall k : nat,
  piu_mu_QeqT (pd_pow2Q_pos (S k)) ((2 # 1) * pd_pow2Q_pos k).
Proof.
  intro k. apply piu_mu_QeqT_i.
  unfold pd_pow2Q_pos, Qeq, Qmult. cbn [pd_pow2_nat Qnum Qden].
  rewrite Pos2Z.inj_mul. change (Zpos 2) with 2%Z. lia.
(* GRADE: M *) Defined.

Lemma pd_pow2Q_neg_S : forall k : nat,
  piu_mu_QeqT ((2 # 1) * pd_pow2Q_neg (S k)) (pd_pow2Q_neg k).
Proof.
  intro k. apply piu_mu_QeqT_i.
  unfold pd_pow2Q_neg, Qeq, Qmult. cbn [pd_pow2_nat Qnum Qden].
  rewrite Pos2Z.inj_mul. change (Zpos 2) with 2%Z. lia.
(* GRADE: M *) Defined.

Lemma pd_pow2_nat_le_Z : forall a b : nat,
  (a <= b)%nat -> (Zpos (pd_pow2_nat a) <= Zpos (pd_pow2_nat b))%Z.
Proof.
  intros a b H. induction H as [| b H IH].
  - lia.
  - rewrite pd_pow2_nat_S, Pos2Z.inj_mul. change (Zpos 2) with 2%Z. lia.
(* GRADE: M *) Defined.

Lemma pd_pow2_nat_lt_Z : forall a b : nat,
  (a < b)%nat -> (Zpos (pd_pow2_nat a) < Zpos (pd_pow2_nat b))%Z.
Proof.
  intros a b H. induction H as [| b H IH].
  - rewrite pd_pow2_nat_S, Pos2Z.inj_mul. change (Zpos 2) with 2%Z.
    assert (Hp : (0 < Zpos (pd_pow2_nat a))%Z) by lia. lia.
  - rewrite pd_pow2_nat_S, Pos2Z.inj_mul. change (Zpos 2) with 2%Z. lia.
(* GRADE: M *) Defined.

Lemma pd_pow2Q_pos_le_mono : forall a b : nat,
  (a <= b)%nat -> piu_mu_QleT (pd_pow2Q_pos a) (pd_pow2Q_pos b).
Proof.
  intros a b H. apply piu_mu_QleT_i.
  unfold pd_pow2Q_pos, Qle. simpl.
  pose proof (pd_pow2_nat_le_Z a b H) as Hz. lia.
(* GRADE: M *) Defined.

Lemma pd_pow2Q_neg_le_mono : forall a b : nat,
  (a <= b)%nat -> piu_mu_QleT (pd_pow2Q_neg b) (pd_pow2Q_neg a).
Proof.
  intros a b H. apply piu_mu_QleT_i.
  unfold pd_pow2Q_neg, Qle. simpl.
  pose proof (pd_pow2_nat_le_Z a b H) as Hz. lia.
(* GRADE: M *) Defined.

Lemma pd_pow2Q_neg_lt_mono : forall a b : nat,
  (a < b)%nat -> piu_mu_QltT (pd_pow2Q_neg b) (pd_pow2Q_neg a).
Proof.
  intros a b H. apply piu_mu_QltT_i.
  unfold pd_pow2Q_neg, Qlt. simpl.
  pose proof (pd_pow2_nat_lt_Z a b H) as Hz. lia.
(* GRADE: M *) Defined.

Definition pd_maxQ (x y : Q) : Q := if Qle_bool x y then y else x.

Definition pd_minQ (x y : Q) : Q := if Qle_bool x y then x else y.

Lemma pd_Qle_bool_false : forall x y : Q,
  Qle_bool x y = false -> (y < x)%Q.
Proof.
  intros [xn xd] [yn yd] H.
  unfold Qle_bool, Qlt in *. simpl in *.
  apply Z.leb_gt in H. exact H.
(* GRADE: M *) Defined.

Definition pd_Qlt_bool (x y : Q) : bool := negb (Qle_bool y x).

Lemma pd_Qlt_bool_true : forall x y : Q,
  pd_Qlt_bool x y = true -> (x < y)%Q.
Proof.
  intros [xn xd] [yn yd] H.
  unfold pd_Qlt_bool, Qlt, Qle_bool in *. simpl in *.
  apply negb_true_iff in H. apply Z.leb_gt in H. exact H.
(* GRADE: M *) Defined.

Lemma pd_maxQ_ge_l : forall x y : Q, piu_mu_QleT x (pd_maxQ x y).
Proof.
  intros x y. unfold pd_maxQ. apply piu_mu_QleT_i.
  destruct (Qle_bool x y) eqn:E.
  - apply Qle_bool_iff. exact E.
  - apply Qle_refl.
(* GRADE: M *) Defined.

Lemma pd_maxQ_ge_r : forall x y : Q, piu_mu_QleT y (pd_maxQ x y).
Proof.
  intros x y. unfold pd_maxQ. apply piu_mu_QleT_i.
  destruct (Qle_bool x y) eqn:E.
  - apply Qle_refl.
  - pose proof (pd_Qle_bool_false x y E). lra.
(* GRADE: M *) Defined.

Lemma pd_maxQ_ub : forall x y z : Q,
  (x <= z)%Q -> (y <= z)%Q -> piu_mu_QleT (pd_maxQ x y) z.
Proof.
  intros x y z Hx Hy. apply piu_mu_QleT_i.
  unfold pd_maxQ. destruct (Qle_bool x y); exact Hy || exact Hx.
(* GRADE: M *) Defined.

Lemma pd_maxQ_lt_ub : forall x y z : Q,
  (x < z)%Q -> (y < z)%Q -> piu_mu_QltT (pd_maxQ x y) z.
Proof.
  intros x y z Hx Hy. apply piu_mu_QltT_i.
  unfold pd_maxQ. destruct (Qle_bool x y); exact Hy || exact Hx.
(* GRADE: M *) Defined.

Lemma pd_maxQ_nonneg : forall x y : Q,
  (0 <= x)%Q -> (0 <= y)%Q -> piu_mu_QleT 0 (pd_maxQ x y).
Proof.
  intros x y Hx Hy. apply piu_mu_QleT_i.
  unfold pd_maxQ. destruct (Qle_bool x y); exact Hy || exact Hx.
(* GRADE: M *) Defined.

Lemma pd_minQ_pos : forall x y : Q,
  (0 < x)%Q -> (0 < y)%Q -> piu_mu_QltT 0 (pd_minQ x y).
Proof.
  intros x y Hx Hy. apply piu_mu_QltT_i.
  unfold pd_minQ. destruct (Qle_bool x y) eqn:E; assumption.
(* GRADE: M *) Defined.

Lemma pd_Qmult_le_compat_l : forall x y z : Q,
  (x <= y)%Q -> (0 <= z)%Q -> (z * x <= z * y)%Q.
Proof.
  intros x y z Hxy Hz.
  rewrite (Qmult_comm z x), (Qmult_comm z y).
  apply Qmult_le_compat_r; try assumption; lra.
(* GRADE: M *) Defined.

Lemma pd_Qmult_lt_compat_l : forall x y z : Q,
  (x < y)%Q -> (0 < z)%Q -> (z * x < z * y)%Q.
Proof.
  intros x y z Hxy Hz.
  rewrite (Qmult_comm z x), (Qmult_comm z y).
  apply Qmult_lt_compat_r; assumption.
(* GRADE: M *) Defined.

Lemma pd_Qmult_le_both : forall a b c d : Q,
  (a <= b)%Q -> (c <= d)%Q -> (0 <= a)%Q -> (0 <= c)%Q -> (a * c <= b * d)%Q.
Proof.
  intros a b c d Hab Hcd Ha Hc.
  exact (Qmult_le_compat_nonneg a b c d (conj Ha Hab) (conj Hc Hcd)).
(* GRADE: M *) Defined.

Lemma pd_Qmult_inv_l : forall x : Q,
  ~ (x == 0)%Q -> (/ x * x == 1)%Q.
Proof.
  intros x Hx. rewrite Qmult_comm. apply Qmult_inv_r. exact Hx.
(* GRADE: M *) Defined.

Lemma pd_Qmult_le_inv_pos : forall x y : Q,
  (0 < x)%Q -> (x <= y)%Q -> (/ y <= / x)%Q.
Proof.
  intros x y Hx Hxy.
  assert (Hy : (0 < y)%Q) by lra.
  assert (Hix : (0 < / x)%Q) by (apply Qinv_lt_0_compat; exact Hx).
  apply Qle_shift_inv_r; [exact Hy |].
  assert (H1 : (/ x * x <= / x * y)%Q) by (apply pd_Qmult_le_compat_l; [exact Hxy | lra]).
  rewrite pd_Qmult_inv_l in H1 by lra. exact H1.
(* GRADE: M *) Defined.

Lemma pd_Qmul_div_cancel : forall a b : Q,
  ~ (b == 0)%Q -> ((a * b) * / b == a)%Q.
Proof.
  intros a b Hb.
  assert (Hc : (b * / b == 1)%Q) by (apply Qmult_inv_r; exact Hb).
  transitivity (a * (b * / b))%Q; [ring | rewrite Hc; ring].
(* GRADE: M *) Defined.

Lemma pd_Qmul_div_cancel_l : forall x y : Q,
  ~ (x == 0)%Q -> ((x * y) * / x == y)%Q.
Proof.
  intros x y Hx.
  assert (Hc : (x * / x == 1)%Q) by (apply Qmult_inv_r; exact Hx).
  transitivity (y * (x * / x))%Q; [ring | rewrite Hc; ring].
(* GRADE: M *) Defined.

Lemma pd_Qpower_S : forall (x : Q) (k : nat),
  (Qpower x (Z.of_nat (S k)) == x * Qpower x (Z.of_nat k))%Q.
Proof.
  intros x k.
  assert (Hs : Z.of_nat (S k) = (Z.of_nat k + 1)%Z) by lia.
  rewrite Hs, (Qpower_plus' x (Z.of_nat k) 1 ltac:(lia)), Qpower_1_r.
  apply Qmult_comm.
(* GRADE: M *) Defined.

Lemma pd_Qpower_wd : forall (a b : Q) (k : nat),
  (a == b)%Q -> (Qpower a (Z.of_nat k) == Qpower b (Z.of_nat k))%Q.
Proof.
  intros a b k Hab. induction k as [| k IH].
  - rewrite !Qpower_0_r. reflexivity.
  - rewrite !pd_Qpower_S, IH, Hab. reflexivity.
(* GRADE: M *) Defined.

(* ========================================================================= *)
(* Section 2. Generic pair-delta upper-cap certificate and integrality       *)
(*            ceiling (LOCK-GAP-5 / T-LOCK8-B3 and B1 row-lock companion).   *)
(* ========================================================================= *)

Definition pd_det (A B : nat -> Z) (n : nat) : Z :=
  (A n * B (S n) - A (S n) * B n)%Z.

(* Standard linear-form value L(n) = A(n) + B(n)*x *)
Definition pd_lin_val (A B : nat -> Z) (x : Q) (n : nat) : Q :=
  (inject_Z (A n) + inject_Z (B n) * x)%Q.

(* Linear-form valuation |a + b*x| and approximation error |q*x - p|. *)
Definition pd_lin_dval (x : Q) (a b : Z) : Q :=
  Qabs (inject_Z a + inject_Z b * x).

Definition pd_qerr (x : Q) (q : nat) (p : Z) : Q :=
  Qabs (inject_Z (Z.of_nat q) * x + inject_Z (- p)).

(* Homogeneous linear-form norm |a*x + b|. *)
Definition pd_hom_dval (x : Q) (a b : Z) : Q :=
  Qabs (inject_Z a * x + inject_Z b).

Lemma pd_det_eq_sl4 : forall n : nat,
  S01_BaseRing.Id (pd_det planb4_g1_A planb4_g1_B n) (planb4_sl4_delta n).
Proof.
  intro n. apply S01_BaseRing.id_refl.
(* GRADE: M *) Defined.

Lemma pd_eq_to_id : forall (A : Set) (x y : A), x = y -> S01_BaseRing.Id x y.
Proof.
  intros A x y H. subst y. apply S01_BaseRing.id_refl.
(* GRADE: M *) Defined.

Lemma pd_nz_ge_1 : forall z : Z,
  S01_BaseRing.Id (Z.eqb z 0) false -> piu_mu_ZleT 1 (Z.abs z).
Proof.
  intros z Hnz. apply piu_mu_ZleT_i.
  assert (E : Z.eqb z 0 = false) by exact (S01_BaseRing.id_eq_SI _ _ _ Hnz).
  apply Z.eqb_neq in E. lia.
(* GRADE: M *) Defined.

Lemma pd_sl4_nz_ge_1 : forall n : nat,
  sl4_ZneT (planb4_sl4_delta n) 0%Z ->
  piu_mu_ZleT 1 (Z.abs (planb4_sl4_delta n)).
Proof.
  intros n Hnz. apply piu_mu_ZleT_i.
  assert (E : Z.eqb (planb4_sl4_delta n) 0 = false).
  { refine (match Hnz as H0 in sl4_Id _ b return (Z.eqb (planb4_sl4_delta n) 0 = b) with
            | sl4_id_refl => eq_refl
            end). }
  apply Z.eqb_neq in E. lia.
(* GRADE: M *) Defined.

Lemma pd_Qabs_inject_Z : forall z : Z,
  (Qabs (inject_Z z) == inject_Z (Z.abs z))%Q.
Proof.
  intro z. unfold Qeq, Qabs, inject_Z. simpl.
  destruct z; simpl; lia.
(* GRADE: M *) Defined.

Lemma pd_inject_Z_nonneg : forall z : Z,
  (0 <= z)%Z -> (0 <= inject_Z z)%Q.
Proof.
  intros z Hz. unfold Qle, inject_Z. simpl.
  destruct z; simpl in *; lia.
(* GRADE: M *) Defined.

Lemma pd_inject_Z_pos : forall z : Z,
  (0 < z)%Z -> (0 < inject_Z z)%Q.
Proof.
  intros z Hz. unfold Qlt, inject_Z. simpl.
  destruct z; simpl in *; lia.
(* GRADE: M *) Defined.

Lemma pd_inject_Z_plus_pos : forall a b : Z,
  (0 < a + b)%Z -> (0 < inject_Z a + inject_Z b)%Q.
Proof.
  intros a b Hab. unfold Qlt, Qplus, inject_Z. simpl.
  rewrite !Z.mul_1_r. simpl. exact Hab.
(* GRADE: M *) Defined.

Lemma pd_Qabs_sub_le : forall u v : Q,
  (Qabs (u - v) <= Qabs u + Qabs v)%Q.
Proof.
  intros u v.
  change (Qabs (u - v)) with (Qabs (u + - v))%Q.
  rewrite <- (Qabs_opp v).
  apply Qabs_triangle.
(* GRADE: M *) Defined.

Lemma pd_Qabs_pos_id : forall u : Q,
  (0 <= u)%Q -> (Qabs u == u)%Q.
Proof.
  intros u Hu. apply Qabs_pos. exact Hu.
(* GRADE: M *) Defined.

Lemma pd_Qle_of_eq : forall x y : Q,
  (x == y)%Q -> (x <= y)%Q.
Proof.
  intros x y H. apply Qle_lteq. right. exact H.
(* GRADE: M *) Defined.

Lemma pd_Qle_eq_l : forall a b c : Q,
  (a == b)%Q -> (b <= c)%Q -> (a <= c)%Q.
Proof.
  intros a b c Hab Hbc.
  apply Qle_trans with (y := b); [apply pd_Qle_of_eq; exact Hab | exact Hbc].
(* GRADE: M *) Defined.

Lemma pd_Qle_eq_r : forall a b c : Q,
  (a <= b)%Q -> (b == c)%Q -> (a <= c)%Q.
Proof.
  intros a b c Hbc Hcd.
  apply Qle_trans with (y := b); [exact Hbc | apply pd_Qle_of_eq; exact Hcd].
(* GRADE: M *) Defined.

Lemma pd_Qlt_of_eq_l : forall a b c : Q,
  (a == b)%Q -> (b < c)%Q -> (a < c)%Q.
Proof.
  intros a b c Hab Hbc.
  exact (Qle_lt_trans a b c (pd_Qle_of_eq a b Hab) Hbc).
(* GRADE: M *) Defined.

Lemma pd_Qlt_of_eq_r : forall a b c : Q,
  (a < b)%Q -> (b == c)%Q -> (a < c)%Q.
Proof.
  intros a b c Hbc Hcd.
  exact (Qlt_le_trans a b c Hbc (pd_Qle_of_eq b c Hcd)).
(* GRADE: M *) Defined.

Lemma pd_Qle_compat : forall a b c d : Q,
  (a == b)%Q -> (b <= c)%Q -> (c == d)%Q -> (a <= d)%Q.
Proof.
  intros a b c d Hab Hbc Hcd.
  apply (pd_Qle_eq_l a b d Hab).
  apply (pd_Qle_eq_r b c d Hbc Hcd).
(* GRADE: M *) Defined.

Lemma pd_Qabs_wd : forall u v : Q,
  (u == v)%Q -> (Qabs u == Qabs v)%Q.
Proof.
  intros [un ud] [vn vd] H.
  unfold Qabs, Qeq, Qle_bool, Qle, Qopp, Qplus, Qmult in *. simpl in *.
  destruct (Z.leb 0 (un * Z.pos vd)) eqn:Eu;
  destruct (Z.leb 0 (vn * Z.pos ud)) eqn:Ev;
  try (apply Z.leb_le in Eu); try (apply Z.leb_gt in Eu);
  try (apply Z.leb_le in Ev); try (apply Z.leb_gt in Ev); lia.
(* GRADE: M *) Defined.

Lemma pd_Qmult_wd : forall a b c d : Q,
  (a == b)%Q -> (c == d)%Q -> (a * c == b * d)%Q.
Proof.
  intros a b c d Hab Hcd.
  apply Qmult_comp; assumption.
(* GRADE: M *) Defined.

Lemma pd_Qdiv_wd : forall a b c d : Q,
  (a == b)%Q -> (c == d)%Q -> (a / c == b / d)%Q.
Proof.
  intros a b c d Hab Hcd. unfold Qdiv.
  apply Qmult_comp; [exact Hab |].
  apply Qinv_comp; exact Hcd.
(* GRADE: M *) Defined.

Lemma pd_Qabs_div : forall u v : Q,
  (Qabs (u / v) == Qabs u / Qabs v)%Q.
Proof.
  intros u v. unfold Qdiv.
  rewrite Qabs_Qmult, Qabs_Qinv. reflexivity.
(* GRADE: M *) Defined.

(* LOCK-8 B1 row-lock (single-side and consecutive-pair forms): pure Z. *)
Theorem pd_row_lock_single : forall (A B : nat -> Z) (n : nat),
  S01_BaseRing.Id (Z.eqb (pd_det A B n) 0) false ->
  S01_BaseRing.Id (andb (Z.eqb (A n) 0) (Z.eqb (B n) 0)) false.
Proof.
  intros A B n Hnz.
  apply pd_eq_to_id.
  assert (E : Z.eqb (pd_det A B n) 0 = false)
    by exact (S01_BaseRing.id_eq_SI _ _ _ Hnz).
  apply Z.eqb_neq in E.
  destruct (Z.eqb (A n) 0) eqn:EA; destruct (Z.eqb (B n) 0) eqn:EB; try reflexivity.
  apply Z.eqb_eq in EA. apply Z.eqb_eq in EB.
  unfold pd_det in E. rewrite EA, EB in E. lia.
(* GRADE: T *) Defined.

Theorem pd_row_lock_pair : forall (A B : nat -> Z) (m : nat),
  S01_BaseRing.Id (Z.eqb (pd_det A B m) 0) false ->
  S01_BaseRing.Id (Z.eqb (pd_det A B (S m)) 0) false ->
  S01_BaseRing.Id (andb (Z.eqb (A (S m)) 0) (Z.eqb (B (S m)) 0)) false.
Proof.
  intros A B m _ H2.
  exact (pd_row_lock_single A B (S m) H2).
(* GRADE: M *) Defined.

(* Compatibility with piu_mu_criterion.v:14 identity a*q + b*p = q*(a+b*x) - b*(q*x-p). *)
Theorem pd_lin_dval_satisfies_Htri : forall (x : Q) (a b p : Z) (q : nat),
  (1 <= q)%nat ->
  piu_mu_and2
    (piu_mu_QleT 0 (pd_lin_dval x a b))
    (piu_mu_QleT
       (inject_Z (Z.abs (a * Z.of_nat q + b * p)))
       (inject_Z (Z.of_nat q) * pd_lin_dval x a b
        + inject_Z (Z.abs b) * pd_qerr x q p)%Q).
Proof.
  intros x a b p q Hq.
  apply piu_mu_and2_i.
  - apply piu_mu_QleT_i. unfold pd_lin_dval. apply Qabs_nonneg.
  - apply piu_mu_QleT_i.
    assert (Hid : (inject_Z (a * Z.of_nat q + b * p)
                   == inject_Z (Z.of_nat q) * (inject_Z a + inject_Z b * x)
                      + (- inject_Z b) * (inject_Z (Z.of_nat q) * x + inject_Z (- p)))%Q).
    { assert (Hinj : forall u v : Z,
        (inject_Z (u * Z.of_nat q + v * p)
         == inject_Z u * inject_Z (Z.of_nat q) + inject_Z v * inject_Z p)%Q).
      { intros u v. unfold Qeq, Qplus, Qmult, inject_Z. simpl. ring. }
      assert (Hnegp : (inject_Z (- p) == - inject_Z p)%Q)
        by (unfold Qeq, Qopp, inject_Z; simpl; lia).
      rewrite Hinj, Hnegp. ring. }
    assert (Htri1 : (Qabs (inject_Z (a * Z.of_nat q + b * p))
                     <= inject_Z (Z.of_nat q) * Qabs (inject_Z a + inject_Z b * x)
                        + inject_Z (Z.abs b) * Qabs (inject_Z (Z.of_nat q) * x + inject_Z (- p)))%Q).
    { rewrite (pd_Qabs_wd _ _ Hid).
      eapply Qle_trans; [apply Qabs_triangle |].
      assert (Hqnn : (0 <= inject_Z (Z.of_nat q))%Q).
      { apply pd_inject_Z_nonneg. pose proof (Nat2Z.is_nonneg q). lia. }
      assert (Hbnn : (0 <= inject_Z (Z.abs b))%Q).
      { apply pd_inject_Z_nonneg. lia. }
      assert (H1 : (Qabs (inject_Z (Z.of_nat q) * (inject_Z a + inject_Z b * x))
                    == inject_Z (Z.of_nat q) * Qabs (inject_Z a + inject_Z b * x))%Q).
      { rewrite Qabs_Qmult.
        assert (Hqabs : (Qabs (inject_Z (Z.of_nat q)) == inject_Z (Z.of_nat q))%Q).
        { rewrite pd_Qabs_inject_Z.
          assert (Hz : (Z.abs (Z.of_nat q) = Z.of_nat q)%Z)
            by (pose proof (Nat2Z.is_nonneg q); lia).
          rewrite Hz. reflexivity. }
        rewrite Hqabs. reflexivity. }
      assert (H2 : (Qabs (- inject_Z b * (inject_Z (Z.of_nat q) * x + inject_Z (- p)))
                    == inject_Z (Z.abs b) * Qabs (inject_Z (Z.of_nat q) * x + inject_Z (- p)))%Q).
      { rewrite Qabs_Qmult, Qabs_opp, pd_Qabs_inject_Z. reflexivity. }
      rewrite H1, H2. apply Qle_refl. }
    rewrite <- pd_Qabs_inject_Z. exact Htri1.
(* GRADE: T *) Defined.

(* Homogeneous twin: a*p + b*q = q*(a*x + b) - a*(q*x - p). *)
Theorem pd_hom_dval_satisfies_Htri : forall (x : Q) (a b p : Z) (q : nat),
  (1 <= q)%nat ->
  piu_mu_and2
    (piu_mu_QleT 0 (pd_hom_dval x a b))
    (piu_mu_QleT
       (inject_Z (Z.abs (a * p + b * Z.of_nat q)))
       (inject_Z (Z.of_nat q) * pd_hom_dval x a b
        + inject_Z (Z.abs a) * pd_qerr x q p)%Q).
Proof.
  intros x a b p q Hq.
  apply piu_mu_and2_i.
  - apply piu_mu_QleT_i. unfold pd_hom_dval. apply Qabs_nonneg.
  - apply piu_mu_QleT_i.
    assert (Hid : (inject_Z (a * p + b * Z.of_nat q)
                   == inject_Z (Z.of_nat q) * (inject_Z a * x + inject_Z b)
                      + (- inject_Z a) * (inject_Z (Z.of_nat q) * x + inject_Z (- p)))%Q).
    { assert (Hinj : (inject_Z (a * p + b * Z.of_nat q)
                      == inject_Z a * inject_Z p + inject_Z b * inject_Z (Z.of_nat q))%Q).
      { unfold Qeq, Qplus, Qmult, inject_Z. simpl. ring. }
      assert (Hnegp : (inject_Z (- p) == - inject_Z p)%Q)
        by (unfold Qeq, Qopp, inject_Z; simpl; lia).
      rewrite Hinj, Hnegp. ring. }
    assert (Htri1 : (Qabs (inject_Z (a * p + b * Z.of_nat q))
                     <= inject_Z (Z.of_nat q) * Qabs (inject_Z a * x + inject_Z b)
                        + inject_Z (Z.abs a) * Qabs (inject_Z (Z.of_nat q) * x + inject_Z (- p)))%Q).
    { rewrite (pd_Qabs_wd _ _ Hid).
      eapply Qle_trans; [apply Qabs_triangle |].
      assert (Hqnn : (0 <= inject_Z (Z.of_nat q))%Q).
      { apply pd_inject_Z_nonneg. pose proof (Nat2Z.is_nonneg q). lia. }
      assert (H1 : (Qabs (inject_Z (Z.of_nat q) * (inject_Z a * x + inject_Z b))
                    == inject_Z (Z.of_nat q) * Qabs (inject_Z a * x + inject_Z b))%Q).
      { rewrite Qabs_Qmult.
        assert (Hqabs : (Qabs (inject_Z (Z.of_nat q)) == inject_Z (Z.of_nat q))%Q).
        { rewrite pd_Qabs_inject_Z.
          assert (Hz : (Z.abs (Z.of_nat q) = Z.of_nat q)%Z)
            by (pose proof (Nat2Z.is_nonneg q); lia).
          rewrite Hz. reflexivity. }
        rewrite Hqabs. reflexivity. }
      assert (H2 : (Qabs (- inject_Z a * (inject_Z (Z.of_nat q) * x + inject_Z (- p)))
                    == inject_Z (Z.abs a) * Qabs (inject_Z (Z.of_nat q) * x + inject_Z (- p)))%Q).
      { rewrite Qabs_Qmult, Qabs_opp, pd_Qabs_inject_Z. reflexivity. }
      rewrite H1, H2. apply Qle_refl. }
    rewrite <- pd_Qabs_inject_Z. exact Htri1.
(* GRADE: T *) Defined.

(* Exact rational approximation link: for x = p/q (q >= 1),
   L(n) = A(n) + B(n)*(p/q) = (A(n)*q + B(n)*p)/q. *)
Lemma pd_lin_val_rat_eq : forall (A B : nat -> Z) (n : nat) (p : Z) (q : nat),
  (1 <= q)%nat ->
  piu_mu_QeqT
    (pd_lin_val A B (inject_Z p / inject_Z (Z.of_nat q)) n)
    (inject_Z (A n * Z.of_nat q + B n * p) / inject_Z (Z.of_nat q)).
Proof.
  intros A B n p q Hq. apply piu_mu_QeqT_i.
  assert (Hqnz : ~ (inject_Z (Z.of_nat q) == 0)%Q).
  { unfold Qeq, inject_Z. simpl. pose proof (Nat2Z.is_nonneg q). lia. }
  assert (Hinj : (inject_Z (A n * Z.of_nat q + B n * p)
                  == inject_Z (A n) * inject_Z (Z.of_nat q) + inject_Z (B n) * inject_Z p)%Q).
  { unfold Qeq, Qplus, Qmult, inject_Z. simpl. ring. }
  rewrite Hinj. unfold pd_lin_val. field. exact Hqnz.
(* GRADE: M *) Defined.

(* Exact Z elimination identities: eliminating x (B-side) and 1 (A-side). *)
Lemma pd_elim_B_Z : forall (A B : nat -> Z) (n : nat) (p q : Z),
  (B (S n) * (A n * q + B n * p) - B n * (A (S n) * q + B (S n) * p)
   = pd_det A B n * q)%Z.
Proof.
  intros A B n p q. unfold pd_det. ring.
(* GRADE: M *) Defined.

Lemma pd_elim_A_Z : forall (A B : nat -> Z) (n : nat) (p q : Z),
  (A (S n) * (A n * q + B n * p) - A n * (A (S n) * q + B (S n) * p)
   = - (pd_det A B n * p))%Z.
Proof.
  intros A B n p q. unfold pd_det. ring.
(* GRADE: M *) Defined.

Lemma pd_inject_Z_det : forall (A B : nat -> Z) (n : nat),
  (inject_Z (pd_det A B n)
   == inject_Z (A n) * inject_Z (B (S n)) - inject_Z (A (S n)) * inject_Z (B n))%Q.
Proof.
  intros A B n. unfold pd_det, Qeq, Qminus, Qplus, Qopp, Qmult, inject_Z. simpl. ring.
(* GRADE: M *) Defined.

(* Exact Q elimination identities on pd_lin_val A B x. *)
Theorem pd_elim_B_Q : forall (A B : nat -> Z) (x : Q) (n : nat),
  piu_mu_QeqT
    (inject_Z (B (S n)) * pd_lin_val A B x n
     - inject_Z (B n) * pd_lin_val A B x (S n))%Q
    (inject_Z (pd_det A B n)).
Proof.
  intros A B x n. apply piu_mu_QeqT_i.
  unfold pd_lin_val. rewrite pd_inject_Z_det. ring.
(* GRADE: M *) Defined.

Theorem pd_elim_A_Q : forall (A B : nat -> Z) (x : Q) (n : nat),
  piu_mu_QeqT
    (inject_Z (A (S n)) * pd_lin_val A B x n
     - inject_Z (A n) * pd_lin_val A B x (S n))%Q
    (- inject_Z (pd_det A B n) * x)%Q.
Proof.
  intros A B x n. apply piu_mu_QeqT_i.
  unfold pd_lin_val. rewrite pd_inject_Z_det. ring.
(* GRADE: M *) Defined.

Theorem pd_elim_B_abs_Q : forall (A B : nat -> Z) (x : Q) (n : nat),
  piu_mu_QleT
    (inject_Z (Z.abs (pd_det A B n)))
    (inject_Z (Z.abs (B (S n))) * Qabs (pd_lin_val A B x n)
     + inject_Z (Z.abs (B n)) * Qabs (pd_lin_val A B x (S n)))%Q.
Proof.
  intros A B x n.
  destruct (pd_elim_B_Q A B x n) as [Heq].
  apply piu_mu_QleT_i.
  assert (H1 : (Qabs (inject_Z (pd_det A B n))
                == Qabs (inject_Z (B (S n)) * pd_lin_val A B x n
                         - inject_Z (B n) * pd_lin_val A B x (S n)))%Q).
  { symmetry. apply pd_Qabs_wd. exact Heq. }
  assert (Htri : (Qabs (inject_Z (B (S n)) * pd_lin_val A B x n
                        - inject_Z (B n) * pd_lin_val A B x (S n))
                  <= Qabs (inject_Z (B (S n)) * pd_lin_val A B x n)
                     + Qabs (inject_Z (B n) * pd_lin_val A B x (S n)))%Q)
    by apply pd_Qabs_sub_le.
  assert (Hm1 : (Qabs (inject_Z (B (S n)) * pd_lin_val A B x n)
                 == inject_Z (Z.abs (B (S n))) * Qabs (pd_lin_val A B x n))%Q).
  { rewrite Qabs_Qmult, pd_Qabs_inject_Z. reflexivity. }
  assert (Hm2 : (Qabs (inject_Z (B n) * pd_lin_val A B x (S n))
                 == inject_Z (Z.abs (B n)) * Qabs (pd_lin_val A B x (S n)))%Q).
  { rewrite Qabs_Qmult, pd_Qabs_inject_Z. reflexivity. }
  assert (Hstep1 : (Qabs (inject_Z (pd_det A B n))
                    <= Qabs (inject_Z (B (S n)) * pd_lin_val A B x n)
                       + Qabs (inject_Z (B n) * pd_lin_val A B x (S n)))%Q).
  { set (sub := inject_Z (B (S n)) * pd_lin_val A B x n
                - inject_Z (B n) * pd_lin_val A B x (S n)) in *.
    apply Qle_trans with (y := Qabs sub); [apply pd_Qle_of_eq; exact H1 | exact Htri]. }
  eapply pd_Qle_compat.
  - symmetry. apply pd_Qabs_inject_Z.
  - exact Hstep1.
  - rewrite Hm1, Hm2. reflexivity.
(* GRADE: T *) Defined.

Theorem pd_elim_A_abs_Q : forall (A B : nat -> Z) (x : Q) (n : nat),
  piu_mu_QleT
    (inject_Z (Z.abs (pd_det A B n)) * Qabs x)
    (inject_Z (Z.abs (A (S n))) * Qabs (pd_lin_val A B x n)
     + inject_Z (Z.abs (A n)) * Qabs (pd_lin_val A B x (S n)))%Q.
Proof.
  intros A B x n.
  destruct (pd_elim_A_Q A B x n) as [Heq].
  apply piu_mu_QleT_i.
  assert (H1 : (Qabs (inject_Z (pd_det A B n) * x)
                == Qabs (inject_Z (A (S n)) * pd_lin_val A B x n
                         - inject_Z (A n) * pd_lin_val A B x (S n)))%Q).
  { symmetry. rewrite (pd_Qabs_wd _ _ Heq).
    rewrite <- Qabs_opp.
    apply pd_Qabs_wd. ring. }
  assert (Htri : (Qabs (inject_Z (A (S n)) * pd_lin_val A B x n
                        - inject_Z (A n) * pd_lin_val A B x (S n))
                  <= Qabs (inject_Z (A (S n)) * pd_lin_val A B x n)
                     + Qabs (inject_Z (A n) * pd_lin_val A B x (S n)))%Q)
    by apply pd_Qabs_sub_le.
  assert (Hm0 : (Qabs (inject_Z (pd_det A B n) * x)
                 == inject_Z (Z.abs (pd_det A B n)) * Qabs x)%Q).
  { rewrite Qabs_Qmult, pd_Qabs_inject_Z. reflexivity. }
  assert (Hm1 : (Qabs (inject_Z (A (S n)) * pd_lin_val A B x n)
                 == inject_Z (Z.abs (A (S n))) * Qabs (pd_lin_val A B x n))%Q).
  { rewrite Qabs_Qmult, pd_Qabs_inject_Z. reflexivity. }
  assert (Hm2 : (Qabs (inject_Z (A n) * pd_lin_val A B x (S n))
                 == inject_Z (Z.abs (A n)) * Qabs (pd_lin_val A B x (S n)))%Q).
  { rewrite Qabs_Qmult, pd_Qabs_inject_Z. reflexivity. }
  assert (Hstep1 : (Qabs (inject_Z (pd_det A B n) * x)
                    <= Qabs (inject_Z (A (S n)) * pd_lin_val A B x n)
                       + Qabs (inject_Z (A n) * pd_lin_val A B x (S n)))%Q).
  { set (sub := inject_Z (A (S n)) * pd_lin_val A B x n
                - inject_Z (A n) * pd_lin_val A B x (S n)) in *.
    apply Qle_trans with (y := Qabs sub); [apply pd_Qle_of_eq; exact H1 | exact Htri]. }
  eapply pd_Qle_compat.
  - symmetry. exact Hm0.
  - exact Hstep1.
  - rewrite Hm1, Hm2. reflexivity.
(* GRADE: T *) Defined.

(* Generic pair-maximum lower bound helper: from 1 <= u * a + v * b with
   0 <= u, 0 <= v, 0 < u + v, derive 1/(u+v) <= max(a, b). *)
Lemma pd_pair_lb_from_elim : forall u v a b : Q,
  (0 <= u)%Q -> (0 <= v)%Q -> (0 < u + v)%Q ->
  (0 <= a)%Q -> (0 <= b)%Q ->
  ((1 # 1) <= u * a + v * b)%Q ->
  piu_mu_QleT ((1 # 1) / (u + v)) (pd_maxQ a b).
Proof.
  intros u v a b Hu Hv Huv Ha Hb Helim.
  apply piu_mu_QleT_i.
  assert (Huvnz : ~ (u + v == 0)%Q) by lra.
  destruct (pd_maxQ_ge_l a b) as [Hma].
  destruct (pd_maxQ_ge_r a b) as [Hmb].
  destruct (pd_maxQ_nonneg a b Ha Hb) as [Hmnn].
  assert (Hsum : (u * a + v * b <= (u + v) * pd_maxQ a b)%Q).
  { assert (H1 : (u * a <= u * pd_maxQ a b)%Q) by (apply pd_Qmult_le_compat_l; assumption).
    assert (H2 : (v * b <= v * pd_maxQ a b)%Q) by (apply pd_Qmult_le_compat_l; assumption).
    lra. }
  assert (Hge1 : ((1 # 1) <= (u + v) * pd_maxQ a b)%Q) by lra.
  assert (Hinvpos : (0 < / (u + v))%Q).
  { apply Qinv_lt_0_compat. exact Huv. }
  assert (Hmul : ((1 # 1) * / (u + v) <= ((u + v) * pd_maxQ a b) * / (u + v))%Q).
  { apply Qmult_le_compat_r; try assumption; lra. }
  assert (Hr : (((u + v) * pd_maxQ a b) * / (u + v) == pd_maxQ a b)%Q).
  { field. exact Huvnz. }
  eapply pd_Qle_compat; [unfold Qdiv; reflexivity | exact Hmul | exact Hr].
(* GRADE: M *) Defined.

(* Sharp denominator-exact pair lower bounds on L(n) = A(n) + B(n)*x. *)
Theorem pd_pair_lb_B_exact : forall (A B : nat -> Z) (x : Q) (n : nat),
  piu_mu_ZleT 1 (Z.abs (pd_det A B n)) ->
  piu_mu_QleT
    ((1 # 1) / inject_Z (Z.abs (B (S n)) + Z.abs (B n)))
    (pd_maxQ (Qabs (pd_lin_val A B x n)) (Qabs (pd_lin_val A B x (S n)))).
Proof.
  intros A B x n Hnz.
  destruct Hnz as [Hnz].
  destruct (pd_elim_B_abs_Q A B x n) as [Helim].
  assert (H1Z : (inject_Z 1 <= inject_Z (Z.abs (pd_det A B n)))%Q).
  { unfold Qle, inject_Z. simpl. lia. }
  change (inject_Z 1) with (1 # 1) in H1Z.
  assert (Hsum_eq : (inject_Z (Z.abs (B (S n))) + inject_Z (Z.abs (B n))
                     == inject_Z (Z.abs (B (S n)) + Z.abs (B n)))%Q).
  { unfold Qeq, Qplus, inject_Z. simpl. lia. }
  assert (Hu : (0 <= inject_Z (Z.abs (B (S n))))%Q) by (apply pd_inject_Z_nonneg; lia).
  assert (Hv : (0 <= inject_Z (Z.abs (B n)))%Q) by (apply pd_inject_Z_nonneg; lia).
  assert (Hsum_pos : (0 < Z.abs (B (S n)) + Z.abs (B n))%Z).
  { destruct (Z.eq_dec (B (S n)) 0) as [Eb1 | Eb1];
    destruct (Z.eq_dec (B n) 0) as [Eb2 | Eb2].
    - unfold pd_det in Hnz. rewrite Eb1, Eb2 in Hnz. lia.
    - assert (Hb : (0 < Z.abs (B n))%Z) by (destruct (B n); simpl in *; lia). lia.
    - assert (Hb : (0 < Z.abs (B (S n)))%Z) by (destruct (B (S n)); simpl in *; lia). lia.
    - assert (Hb : (0 < Z.abs (B (S n)))%Z) by (destruct (B (S n)); simpl in *; lia). lia. }
  assert (Huv : (0 < inject_Z (Z.abs (B (S n))) + inject_Z (Z.abs (B n)))%Q)
    by (apply pd_inject_Z_plus_pos; exact Hsum_pos).
  destruct (pd_pair_lb_from_elim _ _ _ _ Hu Hv Huv
              (Qabs_nonneg (pd_lin_val A B x n))
              (Qabs_nonneg (pd_lin_val A B x (S n)))
              ltac:(lra)) as [Hres].
  apply piu_mu_QleT_i. unfold Qdiv in *.
  assert (Hinv : (/ inject_Z (Z.abs (B (S n)) + Z.abs (B n))
                  <= / (inject_Z (Z.abs (B (S n))) + inject_Z (Z.abs (B n))))%Q).
  { apply pd_Qmult_le_inv_pos; [exact Huv | apply pd_Qle_of_eq; exact Hsum_eq]. }
  eapply Qle_trans; [apply pd_Qmult_le_compat_l; [exact Hinv | lra] | exact Hres].
(* GRADE: T *) Defined.

Theorem pd_pair_lb_A_exact : forall (A B : nat -> Z) (x : Q) (n : nat),
  piu_mu_ZleT 1 (Z.abs (pd_det A B n)) ->
  piu_mu_QleT (1 # 1) (Qabs x) ->
  piu_mu_QleT
    ((1 # 1) / inject_Z (Z.abs (A (S n)) + Z.abs (A n)))
    (pd_maxQ (Qabs (pd_lin_val A B x n)) (Qabs (pd_lin_val A B x (S n)))).
Proof.
  intros A B x n Hnz Hx.
  destruct Hnz as [Hnz]. destruct Hx as [Hx].
  destruct (pd_elim_A_abs_Q A B x n) as [Helim].
  assert (H1Z : (inject_Z 1 <= inject_Z (Z.abs (pd_det A B n)))%Q).
  { unfold Qle, inject_Z. simpl. lia. }
  change (inject_Z 1) with (1 # 1) in H1Z.
  assert (Hprod : ((1 # 1) <= inject_Z (Z.abs (pd_det A B n)) * Qabs x)%Q).
  { assert (H1 : ((1 # 1) == (1 # 1) * (1 # 1))%Q) by ring.
    eapply pd_Qle_eq_l; [exact H1 |].
    apply pd_Qmult_le_both; [exact H1Z | exact Hx | lra | lra]. }
  assert (Hsum_eq : (inject_Z (Z.abs (A (S n))) + inject_Z (Z.abs (A n))
                     == inject_Z (Z.abs (A (S n)) + Z.abs (A n)))%Q).
  { unfold Qeq, Qplus, inject_Z. simpl. lia. }
  assert (Hu : (0 <= inject_Z (Z.abs (A (S n))))%Q) by (apply pd_inject_Z_nonneg; lia).
  assert (Hv : (0 <= inject_Z (Z.abs (A n)))%Q) by (apply pd_inject_Z_nonneg; lia).
  assert (Hsum_pos : (0 < Z.abs (A (S n)) + Z.abs (A n))%Z).
  { destruct (Z.eq_dec (A (S n)) 0) as [Ea1 | Ea1];
    destruct (Z.eq_dec (A n) 0) as [Ea2 | Ea2].
    - unfold pd_det in Hnz. rewrite Ea1, Ea2 in Hnz. lia.
    - assert (Ha : (0 < Z.abs (A n))%Z) by (destruct (A n); simpl in *; lia). lia.
    - assert (Ha : (0 < Z.abs (A (S n)))%Z) by (destruct (A (S n)); simpl in *; lia). lia.
    - assert (Ha : (0 < Z.abs (A (S n)))%Z) by (destruct (A (S n)); simpl in *; lia). lia. }
  assert (Huv : (0 < inject_Z (Z.abs (A (S n))) + inject_Z (Z.abs (A n)))%Q)
    by (apply pd_inject_Z_plus_pos; exact Hsum_pos).
  destruct (pd_pair_lb_from_elim _ _ _ _ Hu Hv Huv
              (Qabs_nonneg (pd_lin_val A B x n))
              (Qabs_nonneg (pd_lin_val A B x (S n)))
              ltac:(lra)) as [Hres].
  apply piu_mu_QleT_i. unfold Qdiv in *.
  assert (Hinv : (/ inject_Z (Z.abs (A (S n)) + Z.abs (A n))
                  <= / (inject_Z (Z.abs (A (S n))) + inject_Z (Z.abs (A n))))%Q).
  { apply pd_Qmult_le_inv_pos; [exact Huv | apply pd_Qle_of_eq; exact Hsum_eq]. }
  eapply Qle_trans; [apply pd_Qmult_le_compat_l; [exact Hinv | lra] | exact Hres].
(* GRADE: T *) Defined.

Lemma pd_det_nz_B_sum_pos : forall (A B : nat -> Z) (n : nat),
  piu_mu_ZleT 1 (Z.abs (pd_det A B n)) ->
  (0 < Z.abs (B (S n)) + Z.abs (B n))%Z.
Proof.
  intros A B n [Hnz].
  destruct (Z.eq_dec (B (S n)) 0) as [Eb1 | Eb1];
  destruct (Z.eq_dec (B n) 0) as [Eb2 | Eb2].
  - unfold pd_det in Hnz. rewrite Eb1, Eb2 in Hnz. lia.
  - assert (Hb : (0 < Z.abs (B n))%Z) by (destruct (B n); simpl in *; lia). lia.
  - assert (Hb : (0 < Z.abs (B (S n)))%Z) by (destruct (B (S n)); simpl in *; lia). lia.
  - assert (Hb : (0 < Z.abs (B (S n)))%Z) by (destruct (B (S n)); simpl in *; lia). lia.
(* GRADE: M *) Defined.

Theorem pd_pair_lb_min_exact : forall (A B : nat -> Z) (x : Q) (n : nat),
  piu_mu_ZleT 1 (Z.abs (pd_det A B n)) ->
  piu_mu_QleT (1 # 1) (Qabs x) ->
  piu_mu_QleT
    ((1 # 1) / pd_minQ (inject_Z (Z.abs (B (S n)) + Z.abs (B n)))
                       (inject_Z (Z.abs (A (S n)) + Z.abs (A n))))
    (pd_maxQ (Qabs (pd_lin_val A B x n)) (Qabs (pd_lin_val A B x (S n)))).
Proof.
  intros A B x n Hnz Hx.
  set (sB := inject_Z (Z.abs (B (S n)) + Z.abs (B n))) in *.
  set (sA := inject_Z (Z.abs (A (S n)) + Z.abs (A n))) in *.
  destruct (pd_pair_lb_B_exact A B x n Hnz) as [HB].
  destruct (pd_pair_lb_A_exact A B x n Hnz Hx) as [HA].
  set (mx := pd_maxQ (Qabs (pd_lin_val A B x n)) (Qabs (pd_lin_val A B x (S n)))) in *.
  assert (HsBpos : (0 < sB)%Q).
  { unfold sB. apply pd_inject_Z_pos. exact (pd_det_nz_B_sum_pos A B n Hnz). }
  assert (HsApos : (0 < sA)%Q).
  { assert (Hap : (0 < Z.abs (A (S n)) + Z.abs (A n))%Z).
    { destruct Hnz as [Hnz].
      destruct (Z.eq_dec (A (S n)) 0) as [Ea1 | Ea1];
      destruct (Z.eq_dec (A n) 0) as [Ea2 | Ea2].
      - unfold pd_det in Hnz. rewrite Ea1, Ea2 in Hnz. lia.
      - assert (Ha : (0 < Z.abs (A n))%Z) by (destruct (A n); simpl in *; lia). lia.
      - assert (Ha : (0 < Z.abs (A (S n)))%Z) by (destruct (A (S n)); simpl in *; lia). lia.
      - assert (Ha : (0 < Z.abs (A (S n)))%Z) by (destruct (A (S n)); simpl in *; lia). lia. }
    unfold sA. apply pd_inject_Z_pos. exact Hap. }
  assert (Hmpos : (0 < pd_minQ sB sA)%Q) by (apply pd_minQ_pos; assumption).
  apply piu_mu_QleT_i.
  unfold pd_minQ. destruct (Qle_bool sB sA) eqn:E.
  - unfold Qdiv in HB. exact HB.
  - unfold Qdiv in HA. exact HA.
(* GRADE: T *) Defined.

(* ------------------------------------------------------------------------- *)
(* Headline T-LOCK8-B3 pair-delta upper-cap certificate (LOCK-GAP-5):        *)
(*   |delta(n)| >= 1  and  |B k| <= 2^(sigma*k)  ==>                         *)
(*     2^(-sigma*(n+1)-1) <= max(|L n|, |L(n+1)|).                           *)
(* ------------------------------------------------------------------------- *)

Theorem pd_t_lock8_b3_pair_cap : forall (A B : nat -> Z) (sigma : nat) (x : Q) (n : nat),
  piu_mu_ZleT 1 (Z.abs (pd_det A B n)) ->
  piu_mu_ZleT (Z.abs (B n)) (2 ^ Z.of_nat (sigma * n))%Z ->
  piu_mu_ZleT (Z.abs (B (S n))) (2 ^ Z.of_nat (sigma * S n))%Z ->
  piu_mu_QleT
    (pd_pow2Q_neg (sigma * S n + 1))
    (pd_maxQ (Qabs (pd_lin_val A B x n)) (Qabs (pd_lin_val A B x (S n)))).
Proof.
  intros A B sigma x n Hnz HBn HBsn.
  destruct Hnz as [Hnz]. destruct HBn as [HBn]. destruct HBsn as [HBsn].
  set (mx := pd_maxQ (Qabs (pd_lin_val A B x n)) (Qabs (pd_lin_val A B x (S n)))) in *.
  destruct (pd_elim_B_abs_Q A B x n) as [Helim].
  assert (H1 : ((1 # 1) <= inject_Z (Z.abs (B (S n))) * Qabs (pd_lin_val A B x n)
                         + inject_Z (Z.abs (B n)) * Qabs (pd_lin_val A B x (S n)))%Q).
  { assert (Hz : (inject_Z 1 <= inject_Z (Z.abs (pd_det A B n)))%Q).
    { unfold Qle, inject_Z. simpl. lia. }
    change (inject_Z 1) with (1 # 1) in Hz. lra. }
  assert (HBnQ : (inject_Z (Z.abs (B n)) <= pd_pow2Q_pos (sigma * n))%Q).
  { unfold pd_pow2Q_pos, Qle, inject_Z. cbn [Qnum Qden]. rewrite pd_pow2_nat_Z. lia. }
  assert (HBsnQ : (inject_Z (Z.abs (B (S n))) <= pd_pow2Q_pos (sigma * S n))%Q).
  { unfold pd_pow2Q_pos, Qle, inject_Z. cbn [Qnum Qden]. rewrite pd_pow2_nat_Z. lia. }
  assert (Hmono : (pd_pow2Q_pos (sigma * n) <= pd_pow2Q_pos (sigma * S n))%Q).
  { destruct (pd_pow2Q_pos_le_mono (sigma * n) (sigma * S n) ltac:(lia)) as [Hm]. exact Hm. }
  assert (Hnn1 : (0 <= Qabs (pd_lin_val A B x n))%Q) by apply Qabs_nonneg.
  assert (Hnn2 : (0 <= Qabs (pd_lin_val A B x (S n)))%Q) by apply Qabs_nonneg.
  assert (Hm1 : (Qabs (pd_lin_val A B x n) <= mx)%Q)
    by (destruct (pd_maxQ_ge_l (Qabs (pd_lin_val A B x n)) (Qabs (pd_lin_val A B x (S n)))) as [H]; exact H).
  assert (Hm2 : (Qabs (pd_lin_val A B x (S n)) <= mx)%Q)
    by (destruct (pd_maxQ_ge_r (Qabs (pd_lin_val A B x n)) (Qabs (pd_lin_val A B x (S n)))) as [H]; exact H).
  assert (Hmnn : (0 <= mx)%Q)
    by (destruct (pd_maxQ_nonneg (Qabs (pd_lin_val A B x n)) (Qabs (pd_lin_val A B x (S n))) Hnn1 Hnn2) as [H]; exact H).
  assert (Hcomb : ((1 # 1) <= ((2 # 1) * pd_pow2Q_pos (sigma * S n)) * mx)%Q).
  { assert (Ht1 : (inject_Z (Z.abs (B (S n))) * Qabs (pd_lin_val A B x n)
                   <= pd_pow2Q_pos (sigma * S n) * mx)%Q).
    { eapply Qle_trans; [apply Qmult_le_compat_r; [exact HBsnQ | exact Hnn1] |].
      apply pd_Qmult_le_compat_l; [exact Hm1 | destruct (pd_pow2Q_pos_gt0 (sigma * S n)); lra]. }
    assert (Ht2 : (inject_Z (Z.abs (B n)) * Qabs (pd_lin_val A B x (S n))
                   <= pd_pow2Q_pos (sigma * S n) * mx)%Q).
    { eapply Qle_trans; [apply Qmult_le_compat_r; [exact (Qle_trans _ _ _ HBnQ Hmono) | exact Hnn2] |].
      apply pd_Qmult_le_compat_l; [exact Hm2 | destruct (pd_pow2Q_pos_gt0 (sigma * S n)); lra]. }
    lra. }
  apply piu_mu_QleT_i.
  destruct (pd_pow2Q_pos_S (sigma * S n)) as [HS].
  assert (HS' : (pd_pow2Q_pos (sigma * S n + 1) == (2 # 1) * pd_pow2Q_pos (sigma * S n))%Q).
  { assert (Hss : (sigma * S n + 1)%nat = S (sigma * S n)) by lia. rewrite Hss. exact HS. }
  assert (HposR : (0 < pd_pow2Q_pos (sigma * S n + 1))%Q)
    by (destruct (pd_pow2Q_pos_gt0 (sigma * S n + 1)); assumption).
  assert (HinvR : (0 < / pd_pow2Q_pos (sigma * S n + 1))%Q)
    by (apply Qinv_lt_0_compat; exact HposR).
  assert (Hstep : ((1 # 1) <= pd_pow2Q_pos (sigma * S n + 1) * mx)%Q).
  { eapply pd_Qle_eq_r; [exact Hcomb | rewrite HS'; reflexivity]. }
  assert (Hmul : ((1 # 1) * / pd_pow2Q_pos (sigma * S n + 1)
                  <= (pd_pow2Q_pos (sigma * S n + 1) * mx) * / pd_pow2Q_pos (sigma * S n + 1))%Q).
  { apply Qmult_le_compat_r; try assumption; lra. }
  assert (Hrhs : ((pd_pow2Q_pos (sigma * S n + 1) * mx) * / pd_pow2Q_pos (sigma * S n + 1) == mx)%Q)
    by (apply (pd_Qmul_div_cancel_l (pd_pow2Q_pos (sigma * S n + 1)) mx); lra).
  assert (Heqinv : (/ pd_pow2Q_pos (sigma * S n + 1) == pd_pow2Q_neg (sigma * S n + 1))%Q).
  { unfold pd_pow2Q_pos, pd_pow2Q_neg, Qeq, Qinv, inject_Z. simpl. lia. }
  eapply pd_Qle_compat.
  - exact (Qeq_trans _ _ _ (Qmult_1_l _) Heqinv).
  - exact Hmul.
  - exact Hrhs.
(* GRADE: T *) Defined.

(* Abstract-dval version matching arbitrary piu_mu_criterion dval carriers. *)
Theorem pd_t_lock8_b3_pair_cap_dval : forall (A B : nat -> Z) (dval : Z -> Z -> Q)
  (sigma : nat) (n : nat),
  piu_mu_ZleT 1 (Z.abs (pd_det A B n)) ->
  piu_mu_ZleT (Z.abs (B n)) (2 ^ Z.of_nat (sigma * n))%Z ->
  piu_mu_ZleT (Z.abs (B (S n))) (2 ^ Z.of_nat (sigma * S n))%Z ->
  (forall a b : Z, (0 <= dval a b)%Q) ->
  (inject_Z (Z.abs (pd_det A B n))
   <= inject_Z (Z.abs (B (S n))) * dval (A n) (B n)
      + inject_Z (Z.abs (B n)) * dval (A (S n)) (B (S n)))%Q ->
  piu_mu_QleT
    (pd_pow2Q_neg (sigma * S n + 1))
    (pd_maxQ (dval (A n) (B n)) (dval (A (S n)) (B (S n)))).
Proof.
  intros A B dval sigma n Hnz HBn HBsn Hp Helim.
  destruct Hnz as [Hnz]. destruct HBn as [HBn]. destruct HBsn as [HBsn].
  set (mx := pd_maxQ (dval (A n) (B n)) (dval (A (S n)) (B (S n)))) in *.
  assert (H1 : ((1 # 1) <= inject_Z (Z.abs (B (S n))) * dval (A n) (B n)
                         + inject_Z (Z.abs (B n)) * dval (A (S n)) (B (S n)))%Q).
  { assert (Hz : (inject_Z 1 <= inject_Z (Z.abs (pd_det A B n)))%Q).
    { unfold Qle, inject_Z. simpl. lia. }
    change (inject_Z 1) with (1 # 1) in Hz. lra. }
  assert (HBnQ : (inject_Z (Z.abs (B n)) <= pd_pow2Q_pos (sigma * n))%Q).
  { unfold pd_pow2Q_pos, Qle, inject_Z. cbn [Qnum Qden]. rewrite pd_pow2_nat_Z. lia. }
  assert (HBsnQ : (inject_Z (Z.abs (B (S n))) <= pd_pow2Q_pos (sigma * S n))%Q).
  { unfold pd_pow2Q_pos, Qle, inject_Z. cbn [Qnum Qden]. rewrite pd_pow2_nat_Z. lia. }
  assert (Hmono : (pd_pow2Q_pos (sigma * n) <= pd_pow2Q_pos (sigma * S n))%Q).
  { destruct (pd_pow2Q_pos_le_mono (sigma * n) (sigma * S n) ltac:(lia)) as [Hm]. exact Hm. }
  assert (Hnn1 : (0 <= dval (A n) (B n))%Q) by apply Hp.
  assert (Hnn2 : (0 <= dval (A (S n)) (B (S n)))%Q) by apply Hp.
  assert (Hm1 : (dval (A n) (B n) <= mx)%Q)
    by (destruct (pd_maxQ_ge_l (dval (A n) (B n)) (dval (A (S n)) (B (S n)))) as [H]; exact H).
  assert (Hm2 : (dval (A (S n)) (B (S n)) <= mx)%Q)
    by (destruct (pd_maxQ_ge_r (dval (A n) (B n)) (dval (A (S n)) (B (S n)))) as [H]; exact H).
  assert (Hmnn : (0 <= mx)%Q)
    by (destruct (pd_maxQ_nonneg (dval (A n) (B n)) (dval (A (S n)) (B (S n))) Hnn1 Hnn2) as [H]; exact H).
  assert (Hcomb : ((1 # 1) <= ((2 # 1) * pd_pow2Q_pos (sigma * S n)) * mx)%Q).
  { assert (Ht1 : (inject_Z (Z.abs (B (S n))) * dval (A n) (B n)
                   <= pd_pow2Q_pos (sigma * S n) * mx)%Q).
    { eapply Qle_trans; [apply Qmult_le_compat_r; [exact HBsnQ | exact Hnn1] |].
      apply pd_Qmult_le_compat_l; [exact Hm1 | destruct (pd_pow2Q_pos_gt0 (sigma * S n)); lra]. }
    assert (Ht2 : (inject_Z (Z.abs (B n)) * dval (A (S n)) (B (S n))
                   <= pd_pow2Q_pos (sigma * S n) * mx)%Q).
    { eapply Qle_trans; [apply Qmult_le_compat_r; [exact (Qle_trans _ _ _ HBnQ Hmono) | exact Hnn2] |].
      apply pd_Qmult_le_compat_l; [exact Hm2 | destruct (pd_pow2Q_pos_gt0 (sigma * S n)); lra]. }
    lra. }
  apply piu_mu_QleT_i.
  destruct (pd_pow2Q_pos_S (sigma * S n)) as [HS].
  assert (HS' : (pd_pow2Q_pos (sigma * S n + 1) == (2 # 1) * pd_pow2Q_pos (sigma * S n))%Q).
  { assert (Hss : (sigma * S n + 1)%nat = S (sigma * S n)) by lia. rewrite Hss. exact HS. }
  assert (HposR : (0 < pd_pow2Q_pos (sigma * S n + 1))%Q)
    by (destruct (pd_pow2Q_pos_gt0 (sigma * S n + 1)); assumption).
  assert (HinvR : (0 < / pd_pow2Q_pos (sigma * S n + 1))%Q)
    by (apply Qinv_lt_0_compat; exact HposR).
  assert (Hstep : ((1 # 1) <= pd_pow2Q_pos (sigma * S n + 1) * mx)%Q).
  { eapply pd_Qle_eq_r; [exact Hcomb | rewrite HS'; reflexivity]. }
  assert (Hmul : ((1 # 1) * / pd_pow2Q_pos (sigma * S n + 1)
                  <= (pd_pow2Q_pos (sigma * S n + 1) * mx) * / pd_pow2Q_pos (sigma * S n + 1))%Q).
  { apply Qmult_le_compat_r; try assumption; lra. }
  assert (Hrhs : ((pd_pow2Q_pos (sigma * S n + 1) * mx) * / pd_pow2Q_pos (sigma * S n + 1) == mx)%Q)
    by (apply (pd_Qmul_div_cancel_l (pd_pow2Q_pos (sigma * S n + 1)) mx); lra).
  assert (Heqinv : (/ pd_pow2Q_pos (sigma * S n + 1) == pd_pow2Q_neg (sigma * S n + 1))%Q).
  { unfold pd_pow2Q_pos, pd_pow2Q_neg, Qeq, Qinv, inject_Z. simpl. lia. }
  eapply pd_Qle_compat.
  - exact (Qeq_trans _ _ _ (Qmult_1_l _) Heqinv).
  - exact Hmul.
  - exact Hrhs.
(* GRADE: T *) Defined.

(* Direct plug-in for the 39 in-tree planb4_sl4_delta_nz_k anchors on planb4_g1_A/B. *)
Theorem pd_t_lock8_b3_of_sl4_nz : forall (sigma : nat) (x : Q) (n : nat),
  S01_BaseRing.Id (Z.eqb (planb4_sl4_delta n) 0) false ->
  piu_mu_ZleT (Z.abs (planb4_g1_B n)) (2 ^ Z.of_nat (sigma * n))%Z ->
  piu_mu_ZleT (Z.abs (planb4_g1_B (S n))) (2 ^ Z.of_nat (sigma * S n))%Z ->
  piu_mu_QleT
    (pd_pow2Q_neg (sigma * S n + 1))
    (pd_maxQ (Qabs (pd_lin_val planb4_g1_A planb4_g1_B x n))
             (Qabs (pd_lin_val planb4_g1_A planb4_g1_B x (S n)))).
Proof.
  intros sigma x n Hnz HBn HBsn.
  apply (pd_t_lock8_b3_pair_cap planb4_g1_A planb4_g1_B sigma x n).
  - exact (pd_nz_ge_1 (pd_det planb4_g1_A planb4_g1_B n) Hnz).
  - exact HBn.
  - exact HBsn.
(* GRADE: T *) Defined.

(* Contrapositive: strict decay below 2^(-sigma*(n+1)-1) at both n and n+1
   forces delta(n) = 0; hence delta(n) <> 0 strictly forbids it. *)
Theorem pd_t_lock8_b3_cap_contra : forall (A B : nat -> Z) (sigma : nat) (x : Q) (n : nat),
  piu_mu_ZleT (Z.abs (B n)) (2 ^ Z.of_nat (sigma * n))%Z ->
  piu_mu_ZleT (Z.abs (B (S n))) (2 ^ Z.of_nat (sigma * S n))%Z ->
  piu_mu_QltT (Qabs (pd_lin_val A B x n)) (pd_pow2Q_neg (sigma * S n + 1)) ->
  piu_mu_QltT (Qabs (pd_lin_val A B x (S n))) (pd_pow2Q_neg (sigma * S n + 1)) ->
  piu_mu_ZleT (Z.abs (pd_det A B n)) 0.
Proof.
  intros A B sigma x n HBn HBsn Hlt1 Hlt2.
  destruct HBn as [HBn]. destruct HBsn as [HBsn].
  destruct Hlt1 as [Hlt1]. destruct Hlt2 as [Hlt2].
  destruct (pd_elim_B_abs_Q A B x n) as [Helim].
  apply piu_mu_ZleT_i.
  assert (HBnQ : (inject_Z (Z.abs (B n)) <= pd_pow2Q_pos (sigma * n))%Q).
  { unfold pd_pow2Q_pos, Qle, inject_Z. cbn [Qnum Qden]. rewrite pd_pow2_nat_Z. lia. }
  assert (HBsnQ : (inject_Z (Z.abs (B (S n))) <= pd_pow2Q_pos (sigma * S n))%Q).
  { unfold pd_pow2Q_pos, Qle, inject_Z. cbn [Qnum Qden]. rewrite pd_pow2_nat_Z. lia. }
  assert (Hmono : (pd_pow2Q_pos (sigma * n) <= pd_pow2Q_pos (sigma * S n))%Q).
  { destruct (pd_pow2Q_pos_le_mono (sigma * n) (sigma * S n) ltac:(lia)). assumption. }
  assert (Hnn1 : (0 <= Qabs (pd_lin_val A B x n))%Q) by apply Qabs_nonneg.
  assert (Hnn2 : (0 <= Qabs (pd_lin_val A B x (S n)))%Q) by apply Qabs_nonneg.
  assert (Ht1 : (inject_Z (Z.abs (B (S n))) * Qabs (pd_lin_val A B x n)
                 < pd_pow2Q_pos (sigma * S n) * pd_pow2Q_neg (sigma * S n + 1))%Q).
  { eapply Qle_lt_trans; [apply Qmult_le_compat_r; [exact HBsnQ | exact Hnn1] |].
    apply pd_Qmult_lt_compat_l; [exact Hlt1 | destruct (pd_pow2Q_pos_gt0 (sigma * S n)); lra]. }
  assert (Ht2 : (inject_Z (Z.abs (B n)) * Qabs (pd_lin_val A B x (S n))
                 <= pd_pow2Q_pos (sigma * S n) * pd_pow2Q_neg (sigma * S n + 1))%Q).
  { eapply Qle_trans; [apply Qmult_le_compat_r; [exact (Qle_trans _ _ _ HBnQ Hmono) | exact Hnn2] |].
    apply pd_Qmult_le_compat_l; [exact (Qlt_le_weak _ _ Hlt2) | destruct (pd_pow2Q_pos_gt0 (sigma * S n)); lra]. }
  destruct (pd_pow2Q_pos_mul_neg (sigma * S n + 1)) as [Hinv].
  assert (Hhalf : (pd_pow2Q_pos (sigma * S n) * pd_pow2Q_neg (sigma * S n + 1) == 1 # 2)%Q).
  { assert (Hss : (pd_pow2Q_pos (sigma * S n + 1) == (2 # 1) * pd_pow2Q_pos (sigma * S n))%Q).
    { assert (Hs : (sigma * S n + 1)%nat = S (sigma * S n)) by lia. rewrite Hs. apply pd_pow2Q_pos_S. }
    assert (Hinv_neg : (pd_pow2Q_neg (sigma * S n + 1) == / pd_pow2Q_pos (sigma * S n + 1))%Q).
    { unfold pd_pow2Q_pos, pd_pow2Q_neg, Qeq, Qinv, inject_Z. simpl. lia. }
    rewrite Hinv_neg. unfold Qdiv. rewrite Hss. field.
    destruct (pd_pow2Q_pos_gt0 (sigma * S n)); lra. }
  assert (Hsum : ((2 # 1) * (pd_pow2Q_pos (sigma * S n) * pd_pow2Q_neg (sigma * S n + 1)) == 1)%Q)
    by (rewrite Hhalf; lra).
  assert (Hlt_z : (inject_Z (Z.abs (pd_det A B n)) < 1)%Q) by lra.
  destruct (Z_lt_ge_dec (Z.abs (pd_det A B n)) 1) as [Hok | Hge]; [lia |].
  destruct (piu_mu_Zle_Qle 1 (Z.abs (pd_det A B n)) ltac:(lia)) as [Hge1].
  change (inject_Z 1) with (1 # 1) in Hge1.
  lra.
(* GRADE: T *) Defined.

(* 2-adic sharpened pair-delta cap: when |delta(n)| >= 2^c (from v2(delta) >= c),
   the lower bound improves by factor 2^c: 2^c / 2^(sigma*(n+1)+1) <= max(|L n|, |L(n+1)|). *)
Theorem pd_t_lock8_b3_v2_sharp : forall (A B : nat -> Z) (sigma c : nat) (x : Q) (n : nat),
  piu_mu_ZleT (2 ^ Z.of_nat c) (Z.abs (pd_det A B n)) ->
  piu_mu_ZleT (Z.abs (B n)) (2 ^ Z.of_nat (sigma * n))%Z ->
  piu_mu_ZleT (Z.abs (B (S n))) (2 ^ Z.of_nat (sigma * S n))%Z ->
  piu_mu_QleT
    (pd_pow2Q_pos c)
    (pd_pow2Q_pos (sigma * S n + 1)
     * pd_maxQ (Qabs (pd_lin_val A B x n)) (Qabs (pd_lin_val A B x (S n)))).
Proof.
  intros A B sigma c x n Hdet HBn HBsn.
  destruct Hdet as [Hdet]. destruct HBn as [HBn]. destruct HBsn as [HBsn].
  set (mx := pd_maxQ (Qabs (pd_lin_val A B x n)) (Qabs (pd_lin_val A B x (S n)))) in *.
  destruct (pd_elim_B_abs_Q A B x n) as [Helim].
  assert (HcQ : (pd_pow2Q_pos c <= inject_Z (Z.abs (pd_det A B n)))%Q).
  { unfold pd_pow2Q_pos, Qle, inject_Z. cbn [Qnum Qden]. rewrite pd_pow2_nat_Z. lia. }
  assert (HBnQ : (inject_Z (Z.abs (B n)) <= pd_pow2Q_pos (sigma * n))%Q).
  { unfold pd_pow2Q_pos, Qle, inject_Z. cbn [Qnum Qden]. rewrite pd_pow2_nat_Z. lia. }
  assert (HBsnQ : (inject_Z (Z.abs (B (S n))) <= pd_pow2Q_pos (sigma * S n))%Q).
  { unfold pd_pow2Q_pos, Qle, inject_Z. cbn [Qnum Qden]. rewrite pd_pow2_nat_Z. lia. }
  assert (Hmono : (pd_pow2Q_pos (sigma * n) <= pd_pow2Q_pos (sigma * S n))%Q).
  { destruct (pd_pow2Q_pos_le_mono (sigma * n) (sigma * S n) ltac:(lia)). assumption. }
  assert (Hnn1 : (0 <= Qabs (pd_lin_val A B x n))%Q) by apply Qabs_nonneg.
  assert (Hnn2 : (0 <= Qabs (pd_lin_val A B x (S n)))%Q) by apply Qabs_nonneg.
  assert (Hm1 : (Qabs (pd_lin_val A B x n) <= mx)%Q)
    by (destruct (pd_maxQ_ge_l (Qabs (pd_lin_val A B x n)) (Qabs (pd_lin_val A B x (S n)))) as [H]; exact H).
  assert (Hm2 : (Qabs (pd_lin_val A B x (S n)) <= mx)%Q)
    by (destruct (pd_maxQ_ge_r (Qabs (pd_lin_val A B x n)) (Qabs (pd_lin_val A B x (S n)))) as [H]; exact H).
  assert (Hmnn : (0 <= mx)%Q)
    by (destruct (pd_maxQ_nonneg (Qabs (pd_lin_val A B x n)) (Qabs (pd_lin_val A B x (S n))) Hnn1 Hnn2) as [H]; exact H).
  apply piu_mu_QleT_i.
  assert (Ht1 : (inject_Z (Z.abs (B (S n))) * Qabs (pd_lin_val A B x n)
                 <= pd_pow2Q_pos (sigma * S n) * mx)%Q).
  { eapply Qle_trans; [apply Qmult_le_compat_r; [exact HBsnQ | exact Hnn1] |].
    apply pd_Qmult_le_compat_l; [exact Hm1 | destruct (pd_pow2Q_pos_gt0 (sigma * S n)); lra]. }
  assert (Ht2 : (inject_Z (Z.abs (B n)) * Qabs (pd_lin_val A B x (S n))
                 <= pd_pow2Q_pos (sigma * S n) * mx)%Q).
  { eapply Qle_trans; [apply Qmult_le_compat_r; [exact (Qle_trans _ _ _ HBnQ Hmono) | exact Hnn2] |].
    apply pd_Qmult_le_compat_l; [exact Hm2 | destruct (pd_pow2Q_pos_gt0 (sigma * S n)); lra]. }
  destruct (pd_pow2Q_pos_S (sigma * S n)) as [HS].
  assert (HS' : (pd_pow2Q_pos (sigma * S n + 1) == (2 # 1) * pd_pow2Q_pos (sigma * S n))%Q).
  { assert (Hss : (sigma * S n + 1)%nat = S (sigma * S n)) by lia. rewrite Hss. exact HS. }
  assert (H2 : (pd_pow2Q_pos c <= (2 # 1) * (pd_pow2Q_pos (sigma * S n) * mx))%Q) by lra.
  eapply pd_Qle_eq_r; [exact H2 | rewrite HS', Qmult_assoc; reflexivity].
(* GRADE: T *) Defined.

Theorem pd_t_lock8_b3_v2_sharp_div : forall (A B : nat -> Z) (sigma c : nat) (x : Q) (n : nat),
  piu_mu_ZleT (2 ^ Z.of_nat c) (Z.abs (pd_det A B n)) ->
  piu_mu_ZleT (Z.abs (B n)) (2 ^ Z.of_nat (sigma * n))%Z ->
  piu_mu_ZleT (Z.abs (B (S n))) (2 ^ Z.of_nat (sigma * S n))%Z ->
  piu_mu_QleT
    (pd_pow2Q_pos c / pd_pow2Q_pos (sigma * S n + 1))
    (pd_maxQ (Qabs (pd_lin_val A B x n)) (Qabs (pd_lin_val A B x (S n)))).
Proof.
  intros A B sigma c x n Hdet HBn HBsn.
  set (mx := pd_maxQ (Qabs (pd_lin_val A B x n)) (Qabs (pd_lin_val A B x (S n)))) in *.
  destruct (pd_t_lock8_b3_v2_sharp A B sigma c x n Hdet HBn HBsn) as [Hsh].
  assert (HposR : (0 < pd_pow2Q_pos (sigma * S n + 1))%Q)
    by (destruct (pd_pow2Q_pos_gt0 (sigma * S n + 1)) as [H]; exact H).
  assert (HinvR : (0 < / pd_pow2Q_pos (sigma * S n + 1))%Q)
    by (apply Qinv_lt_0_compat; exact HposR).
  apply piu_mu_QleT_i.
  unfold Qdiv in *.
  assert (Hmul : (pd_pow2Q_pos c * / pd_pow2Q_pos (sigma * S n + 1)
                  <= (pd_pow2Q_pos (sigma * S n + 1) * mx) * / pd_pow2Q_pos (sigma * S n + 1))%Q).
  { apply Qmult_le_compat_r; [exact Hsh | lra]. }
  assert (Hrhs : ((pd_pow2Q_pos (sigma * S n + 1) * mx) * / pd_pow2Q_pos (sigma * S n + 1) == mx)%Q)
    by (apply (pd_Qmul_div_cancel_l (pd_pow2Q_pos (sigma * S n + 1)) mx); lra).
  exact (pd_Qle_eq_r _ _ _ Hmul Hrhs).
(* GRADE: T *) Defined.

(* ------------------------------------------------------------------------- *)
(* Integrality ceiling (dead-end) theorems:                                  *)
(*   1) Pointwise cap: tau * n <= sigma * (S n) + 1 (and + c with v2).       *)
(*   2) Global integer ceiling: tau <= sigma (via witness n = sigma + 2).    *)
(*   3) Global rational-base ceiling: s <= r for arbitrary r, s > 1.         *)
(* ------------------------------------------------------------------------- *)

Lemma pd_pow2Q_inv_pos_eq_neg : forall k : nat,
  (/ pd_pow2Q_pos k == pd_pow2Q_neg k)%Q.
Proof.
  intro k. unfold pd_pow2Q_pos, pd_pow2Q_neg, Qeq, Qinv, inject_Z. simpl. lia.
(* GRADE: M *) Defined.

Lemma pd_mul_pow2_le_1_inv : forall (u : Q) (k : nat),
  (u * pd_pow2Q_pos k <= 1)%Q -> (u <= pd_pow2Q_neg k)%Q.
Proof.
  intros u k Hu.
  destruct (pd_pow2Q_pos_gt0 k) as [Hp].
  assert (Hinv : (0 < / pd_pow2Q_pos k)%Q) by (apply Qinv_lt_0_compat; exact Hp).
  assert (Hm : (u * pd_pow2Q_pos k * / pd_pow2Q_pos k <= (1 # 1) * / pd_pow2Q_pos k)%Q)
    by (apply Qmult_le_compat_r; [exact Hu | lra]).
  assert (Heq1 : (u == u * pd_pow2Q_pos k * / pd_pow2Q_pos k)%Q)
    by (symmetry; apply (pd_Qmul_div_cancel u (pd_pow2Q_pos k)); lra).
  eapply pd_Qle_compat.
  - exact Heq1.
  - exact Hm.
  - exact (Qeq_trans _ _ _ (Qmult_1_l _) (pd_pow2Q_inv_pos_eq_neg k)).
(* GRADE: M *) Defined.

Lemma pd_mul_epos_le_1_neg : forall (u : Q) (k : nat),
  (u * piu_mu_epos k <= 1)%Q -> (u <= pd_pow2Q_neg k)%Q.
Proof.
  intros u k Hu.
  destruct (pd_pow2Q_pos_eq_epos k) as [Heq].
  apply (pd_mul_pow2_le_1_inv u k).
  eapply pd_Qle_eq_l; [rewrite Heq; reflexivity | exact Hu].
(* GRADE: M *) Defined.

Theorem pd_tau_pointwise_cap : forall (A B : nat -> Z) (sigma tau : nat) (x : Q) (n : nat),
  piu_mu_ZleT 1 (Z.abs (pd_det A B n)) ->
  piu_mu_ZleT (Z.abs (B n)) (2 ^ Z.of_nat (sigma * n))%Z ->
  piu_mu_ZleT (Z.abs (B (S n))) (2 ^ Z.of_nat (sigma * S n))%Z ->
  piu_mu_QleT (Qabs (pd_lin_val A B x n) * piu_mu_epos (tau * n)) (1 # 1) ->
  piu_mu_QleT (Qabs (pd_lin_val A B x (S n)) * piu_mu_epos (tau * S n)) (1 # 1) ->
  piu_mu_ZleT (Z.of_nat (tau * n)) (Z.of_nat (sigma * S n + 1)).
Proof.
  intros A B sigma tau x n Hnz HBn HBsn Hv1 Hv2.
  destruct (pd_t_lock8_b3_pair_cap A B sigma x n Hnz HBn HBsn) as [Hcap].
  assert (Htn_le_tsn : (pd_pow2Q_neg (tau * S n) <= pd_pow2Q_neg (tau * n))%Q).
  { destruct (pd_pow2Q_neg_le_mono (tau * n) (tau * S n) ltac:(lia)). assumption. }
  assert (Hu1 : (Qabs (pd_lin_val A B x n) <= pd_pow2Q_neg (tau * n))%Q).
  { destruct Hv1 as [Hv1]. exact (pd_mul_epos_le_1_neg _ _ Hv1). }
  assert (Hu2 : (Qabs (pd_lin_val A B x (S n)) <= pd_pow2Q_neg (tau * n))%Q).
  { destruct Hv2 as [Hv2].
    eapply Qle_trans; [exact (pd_mul_epos_le_1_neg _ _ Hv2) | exact Htn_le_tsn]. }
  destruct (pd_maxQ_ub (Qabs (pd_lin_val A B x n)) (Qabs (pd_lin_val A B x (S n))) _ Hu1 Hu2) as [Hmax_le].
  apply piu_mu_ZleT_i.
  assert (Hcontra : (pd_pow2Q_neg (sigma * S n + 1) <= pd_pow2Q_neg (tau * n))%Q).
  { eapply Qle_trans; [exact Hcap | exact Hmax_le]. }
  unfold pd_pow2Q_neg, Qle in Hcontra. simpl in Hcontra.
  destruct (pd_nat_lt_dec (sigma * S n + 1) (tau * n)) as [Hlt | Hge].
  - pose proof (pd_pow2_nat_lt_Z (sigma * S n + 1) (tau * n) Hlt) as HltZ.
    pose proof (proj1 (Nat2Z.inj_lt _ _) Hlt) as Hz.
    lia.
  - exact (proj1 (Nat2Z.inj_le _ _) Hge).
(* GRADE: T *) Defined.

Lemma pd_Zpow2_ge_1 : forall k : nat, (1 <= 2 ^ Z.of_nat k)%Z.
Proof.
  induction k as [| k IH].
  - simpl. lia.
  - assert (Hs : Z.of_nat (S k) = Z.succ (Z.of_nat k)) by lia.
    rewrite Hs, (Z.pow_succ_r 2 (Z.of_nat k) ltac:(pose proof (Nat2Z.is_nonneg k); lia)).
    lia.
(* GRADE: M *) Defined.

Lemma pd_Zpow2_lt_of_lt : forall u v : nat,
  (Z.of_nat v < Z.of_nat u)%Z -> (2 ^ Z.of_nat v < 2 ^ Z.of_nat u)%Z.
Proof.
  intros u v Huv.
  induction u as [| u IH].
  - lia.
  - destruct (Nat.eq_dec v u) as [Heq | Hne].
    + subst v. assert (Hs : Z.of_nat (S u) = Z.succ (Z.of_nat u)) by lia.
      rewrite Hs, (Z.pow_succ_r 2 (Z.of_nat u) ltac:(pose proof (Nat2Z.is_nonneg u); lia)).
      pose proof (pd_Zpow2_ge_1 u). lia.
    + assert (Hlt : (Z.of_nat v < Z.of_nat u)%Z) by lia.
      specialize (IH Hlt).
      assert (Hs : Z.of_nat (S u) = Z.succ (Z.of_nat u)) by lia.
      rewrite Hs, (Z.pow_succ_r 2 (Z.of_nat u) ltac:(pose proof (Nat2Z.is_nonneg u); lia)).
      pose proof (pd_Zpow2_ge_1 u). lia.
(* GRADE: M *) Defined.

Theorem pd_tau_pointwise_cap_v2 : forall (A B : nat -> Z) (sigma tau c : nat) (x : Q) (n : nat),
  piu_mu_ZleT (2 ^ Z.of_nat c) (Z.abs (pd_det A B n)) ->
  piu_mu_ZleT (Z.abs (B n)) (2 ^ Z.of_nat (sigma * n))%Z ->
  piu_mu_ZleT (Z.abs (B (S n))) (2 ^ Z.of_nat (sigma * S n))%Z ->
  piu_mu_QleT (Qabs (pd_lin_val A B x n) * piu_mu_epos (tau * n)) (1 # 1) ->
  piu_mu_QleT (Qabs (pd_lin_val A B x (S n)) * piu_mu_epos (tau * S n)) (1 # 1) ->
  piu_mu_ZleT (Z.of_nat (tau * n + c)) (Z.of_nat (sigma * S n + 1)).
Proof.
  intros A B sigma tau c x n Hdet HBn HBsn Hv1 Hv2.
  destruct (pd_t_lock8_b3_v2_sharp A B sigma c x n Hdet HBn HBsn) as [Hcap].
  assert (Hu1 : (Qabs (pd_lin_val A B x n) <= pd_pow2Q_neg (tau * n))%Q).
  { destruct Hv1 as [Hv1]. exact (pd_mul_epos_le_1_neg _ _ Hv1). }
  assert (Hu2 : (Qabs (pd_lin_val A B x (S n)) <= pd_pow2Q_neg (tau * n))%Q).
  { destruct (pd_pow2Q_neg_le_mono (tau * n) (tau * S n) ltac:(lia)) as [Hts].
    destruct Hv2 as [Hv2].
    eapply Qle_trans; [exact (pd_mul_epos_le_1_neg _ _ Hv2) | exact Hts]. }
  set (mx := pd_maxQ (Qabs (pd_lin_val A B x n)) (Qabs (pd_lin_val A B x (S n)))) in *.
  destruct (pd_maxQ_ub (Qabs (pd_lin_val A B x n)) (Qabs (pd_lin_val A B x (S n))) _ Hu1 Hu2) as [Hmx].
  assert (Hmxnn : (0 <= mx)%Q)
    by (destruct (pd_maxQ_nonneg (Qabs (pd_lin_val A B x n)) (Qabs (pd_lin_val A B x (S n)))
                    (Qabs_nonneg (pd_lin_val A B x n)) (Qabs_nonneg (pd_lin_val A B x (S n)))) as [H]; exact H).
  assert (Hstep : (pd_pow2Q_pos c <= pd_pow2Q_pos (sigma * S n + 1) * pd_pow2Q_neg (tau * n))%Q).
  { destruct (pd_pow2Q_pos_gt0 (sigma * S n + 1)) as [Hpg].
    eapply Qle_trans; [exact Hcap | apply pd_Qmult_le_compat_l; [exact Hmx | lra]]. }
  apply piu_mu_ZleT_i.
  unfold pd_pow2Q_pos, pd_pow2Q_neg, Qle, Qmult in Hstep.
  cbn [Qnum Qden Pos.mul] in Hstep. rewrite !Z.mul_1_r in Hstep. rewrite ?Z.mul_1_l in Hstep.
  rewrite !pd_pow2_nat_Z in Hstep.
  assert (Hpow_le : (2 ^ Z.of_nat (tau * n + c) <= 2 ^ Z.of_nat (sigma * S n + 1))%Z).
  { assert (Hzadd : Z.of_nat (tau * n + c) = (Z.of_nat c + Z.of_nat (tau * n))%Z) by lia.
    rewrite Hzadd, Z.pow_add_r by lia. exact Hstep. }
  destruct (pd_Z_lt_dec (Z.of_nat (sigma * S n + 1)) (Z.of_nat (tau * n + c))) as [Hbad | Hok].
  - pose proof (pd_Zpow2_lt_of_lt (tau * n + c) (sigma * S n + 1) Hbad) as Hcontra.
    lia.
  - exact Hok.
(* GRADE: T *) Defined.

(* GLOBAL INTEGRALITY CEILING (LOCK-8 B3 dead-end theorem):
   Universal delta(n) <> 0 + |B n| <= 2^(sigma*n) + |L n| <= 2^(-tau*n)
   forces tau <= sigma (witnessed at n = sigma + 2). *)
Theorem pd_tau_le_sigma_ceiling : forall (A B : nat -> Z) (sigma tau : nat) (x : Q),
  (forall n : nat, (1 <= n)%nat -> piu_mu_ZleT 1 (Z.abs (pd_det A B n))) ->
  (forall n : nat, (1 <= n)%nat -> piu_mu_ZleT (Z.abs (B n)) (2 ^ Z.of_nat (sigma * n))%Z) ->
  (forall n : nat, (1 <= n)%nat -> piu_mu_QleT (Qabs (pd_lin_val A B x n) * piu_mu_epos (tau * n)) (1 # 1)) ->
  piu_mu_NleT tau sigma.
Proof.
  intros A B sigma tau x Hnz HB Hv.
  set (n0 := (sigma + 2)%nat).
  assert (Hn0 : (1 <= n0)%nat) by (unfold n0; lia).
  assert (Hn0S : (1 <= S n0)%nat) by (unfold n0; lia).
  pose proof (pd_tau_pointwise_cap A B sigma tau x n0
                (Hnz n0 Hn0) (HB n0 Hn0) (HB (S n0) Hn0S)
                (Hv n0 Hn0) (Hv (S n0) Hn0S)) as Hpt.
  destruct Hpt as [Hz].
  destruct (Nat.ltb sigma tau) eqn:E.
  - assert (Hlt : (sigma < tau)%nat) by (apply Nat.ltb_lt; exact E).
    unfold n0 in Hz.
    assert (Ht2 : (tau * 2 = 2 * tau)%nat) by (apply Nat.mul_comm).
    assert (Hs2 : (sigma * 2 = 2 * sigma)%nat) by (apply Nat.mul_comm).
    assert (Hs3 : (sigma * 3 = sigma + 2 * sigma)%nat).
    { change 3%nat with (1 + 2)%nat. rewrite Nat.mul_add_distr_l, Nat.mul_1_r, Hs2. reflexivity. }
    assert (HS3 : S (sigma + 2) = (sigma + 3)%nat) by lia.
    assert (Hmul1 : (tau * (sigma + 2) = tau * sigma + 2 * tau)%nat)
      by (rewrite Nat.mul_add_distr_l, Ht2; reflexivity).
    assert (Hmul2 : (sigma * S (sigma + 2) + 1 = sigma * sigma + sigma + 2 * sigma + 1)%nat).
    { rewrite HS3, Nat.mul_add_distr_l, Hs3. lia. }
    rewrite Hmul1, Hmul2 in Hz.
    assert (Htau_ge : (sigma + 1 <= tau)%nat) by lia.
    assert (Hms : (sigma * (sigma + 1) <= sigma * tau)%nat)
      by (apply Nat.mul_le_mono_l; exact Htau_ge).
    assert (Hms2 : (sigma * (sigma + 1) = sigma * sigma + sigma)%nat).
    { rewrite Nat.mul_add_distr_l, Nat.mul_1_r. reflexivity. }
    lia.
  - apply piu_mu_NleT_i. apply Nat.ltb_ge. exact E.
(* GRADE: T *) Defined.

(* Constructive Bernoulli inequality in Q: (1 + eps)^k >= 1 + k * eps for eps >= 0. *)
Lemma pd_bernoulli_Q : forall (eps : Q) (k : nat),
  (0 <= eps)%Q ->
  ((1 # 1) + inject_Z (Z.of_nat k) * eps <= Qpower ((1 # 1) + eps) (Z.of_nat k))%Q.
Proof.
  intros eps k Heps.
  induction k as [| k IH].
  - change (Z.of_nat 0) with 0%Z. rewrite Qpower_0_r. unfold inject_Z. lra.
  - rewrite pd_Qpower_S.
    assert (Hge1 : ((1 # 1) <= (1 # 1) + eps)%Q) by lra.
    assert (Hknn : (0 <= inject_Z (Z.of_nat k))%Q)
      by (apply pd_inject_Z_nonneg; pose proof (Nat2Z.is_nonneg k); lia).
    assert (Hke1 : (0 <= inject_Z (Z.of_nat k) * eps)%Q) by (apply Qmult_le_0_compat; assumption).
    assert (Hexp : ((1 # 1) + inject_Z (Z.of_nat (S k)) * eps
                    <= ((1 # 1) + inject_Z (Z.of_nat k) * eps) * ((1 # 1) + eps))%Q).
    { assert (Hring : (((1 # 1) + inject_Z (Z.of_nat k) * eps) * ((1 # 1) + eps)
                       == (1 # 1) + (inject_Z (Z.of_nat k) + 1) * eps
                          + inject_Z (Z.of_nat k) * eps * eps)%Q) by ring.
      assert (Hs2 : (inject_Z (Z.of_nat (S k)) == inject_Z (Z.of_nat k) + 1)%Q).
      { assert (Hz : Z.of_nat (S k) = (Z.of_nat k + 1)%Z) by lia.
        rewrite Hz. unfold Qeq, Qplus, inject_Z. simpl. lia. }
      assert (Hke2 : (0 <= inject_Z (Z.of_nat k) * eps * eps)%Q).
      { apply Qmult_le_0_compat; [apply Qmult_le_0_compat; assumption | exact Heps]. }
      rewrite Hs2, Hring. lra. }
    assert (Hstep1 : ((1 # 1) + inject_Z (Z.of_nat k) * eps
                      <= ((1 # 1) + inject_Z (Z.of_nat k) * eps) * ((1 # 1) + eps))%Q).
    { assert (H1 : (((1 # 1) + inject_Z (Z.of_nat k) * eps) * (1 # 1)
                    <= ((1 # 1) + inject_Z (Z.of_nat k) * eps) * ((1 # 1) + eps))%Q)
        by (apply pd_Qmult_le_compat_l; [exact Hge1 | lra]).
      exact (pd_Qle_eq_l ((1 # 1) + inject_Z (Z.of_nat k) * eps)%Q _ _ (Qeq_sym _ _ (Qmult_1_r _)) H1). }
    assert (Hstep2 : (((1 # 1) + inject_Z (Z.of_nat k) * eps) * ((1 # 1) + eps)
                      <= ((1 # 1) + eps) * Qpower ((1 # 1) + eps) (Z.of_nat k))%Q).
    { eapply pd_Qle_eq_l; [apply Qmult_comm | apply pd_Qmult_le_compat_l; [exact IH | lra]]. }
    set (mid := ((1 # 1) + inject_Z (Z.of_nat k) * eps) * ((1 # 1) + eps)) in *.
    set (rhs := ((1 # 1) + eps) * Qpower ((1 # 1) + eps) (Z.of_nat k)) in *.
    eapply Qle_trans; [exact Hexp | exact Hstep2].
(* GRADE: M *) Defined.

(* Helper: Qpower divides across quotient: (/ r)^k == / (r^k). *)
Lemma pd_Qpower_inv : forall (r : Q) (k : nat),
  (Qpower (/ r) (Z.of_nat k) == / Qpower r (Z.of_nat k))%Q.
Proof.
  intros r k. apply Qinv_power.
(* GRADE: M *) Defined.

(* GLOBAL RATIONAL-BASE INTEGRALITY CEILING (LOCK-8 B3 dead-end for Q rates):
   For any growth base r > 1, decay base s > 1, prefactors C > 0, D > 0:
   if |delta n| >= 1, |B n| <= C * r^n, and |L n| * s^n <= D for all n >= 1,
   then necessarily s <= r (i.e. tau_Q <= sigma_Q for r = 2^sigma_Q, s = 2^tau_Q). *)
Theorem pd_tau_le_sigma_ceiling_Q : forall (A B : nat -> Z) (r s C D : Q) (x : Q),
  ((1 # 1) < r)%Q ->
  ((1 # 1) < s)%Q ->
  (0 < C)%Q ->
  (0 < D)%Q ->
  (forall n : nat, (1 <= n)%nat -> piu_mu_ZleT 1 (Z.abs (pd_det A B n))) ->
  (forall n : nat, (1 <= n)%nat ->
     piu_mu_QleT (inject_Z (Z.abs (B n))) (C * Qpower r (Z.of_nat n))) ->
  (forall n : nat, (1 <= n)%nat ->
     piu_mu_QleT (Qabs (pd_lin_val A B x n) * Qpower s (Z.of_nat n)) D) ->
  piu_mu_QleT s r.
Proof.
  intros A B r s C D x Hr1 Hs1 HC HD Hnz HB Hv.
  apply piu_mu_QleT_i.
  destruct (Qlt_le_dec r s) as [Hrs_lt | Hsr].
  - exfalso.
    assert (Hrs_le : (r <= s)%Q) by exact (Qlt_le_weak r s Hrs_lt).
    set (eps := (s - r) / r) in *.
    assert (Hrpos : (0 < r)%Q) by lra.
    assert (Hspos : (0 < s)%Q) by lra.
    assert (Heps : (0 < eps)%Q).
    { unfold eps, Qdiv. assert (Hinv : (0 < / r)%Q) by (apply Qinv_lt_0_compat; exact Hrpos).
      assert (Hnum : (0 < s - r)%Q) by lra.
      apply Qmult_lt_0_compat; [exact Hnum | exact Hinv]. }
    (* Construct explicit threshold k0 >= 1 such that 2 * r * C * D < k0 * eps *)
    set (M := (2 # 1) * r * C * D / eps).
    assert (HMpos : (0 < M)%Q).
    { unfold M, Qdiv.
      assert (Hn : (0 < (2 # 1) * r * C * D)%Q).
      { apply Qmult_lt_0_compat; [apply Qmult_lt_0_compat; [apply Qmult_lt_0_compat; [lra | exact Hrpos] | exact HC] | exact HD]. }
      assert (Hi : (0 < / eps)%Q) by (apply Qinv_lt_0_compat; exact Heps).
      apply Qmult_lt_0_compat; [exact Hn | exact Hi]. }
    assert (HM_num_pos : (0 < Qnum M)%Z).
    { pose proof HMpos as Hmp. unfold Qlt in Hmp.
      change (Qnum 0) with 0%Z in Hmp.
      change (QDen (0 # 1)) with 1%Z in Hmp.
      rewrite Z.mul_0_l, Z.mul_1_r in Hmp. exact Hmp. }
    set (k0_nat := Z.to_nat (Z.max 1 (Qnum M + 1))).
    assert (Hk0_Z : Z.of_nat k0_nat = Z.max 1%Z (Qnum M + 1)%Z).
    { unfold k0_nat. rewrite Z2Nat.id by lia. reflexivity. }
    assert (Hk0_ge1 : (1 <= k0_nat)%nat) by lia.
    assert (Hk0_gt_M : (M < inject_Z (Z.of_nat k0_nat))%Q).
    { assert (Hlt_inj : forall (q : Q) (z : Z), (Qnum q < z * QDen q)%Z -> (q < inject_Z z)%Q).
      { intros q z H. unfold Qlt, inject_Z.
        change (QDen (z # 1)) with 1%Z.
        change (Qnum (z # 1)) with z.
        rewrite Z.mul_1_r. exact H. }
      apply Hlt_inj. rewrite Hk0_Z.
      assert (H1z : (1 <= Qnum M + 1)%Z) by lia.
      assert (Hmax_eq : Z.max 1%Z (Qnum M + 1)%Z = (Qnum M + 1)%Z).
      { apply Z.max_r. exact H1z. }
      rewrite Hmax_eq.
      assert (Hlt1 : (Qnum M < (Qnum M + 1) * 1)%Z) by (rewrite Z.mul_1_r; lia).
      set (m1 := ((Qnum M + 1) * 1)%Z) in *.
      eapply Z.lt_le_trans; [exact Hlt1 |].
      apply Z.mul_le_mono_nonneg_l; [lia |].
      destruct (Qden M); simpl; discriminate. }
    assert (Hbern : ((1 # 1) + inject_Z (Z.of_nat k0_nat) * eps
                     <= Qpower ((1 # 1) + eps) (Z.of_nat k0_nat))%Q).
    { exact (pd_bernoulli_Q eps k0_nat ltac:(lra)). }
    assert (Hsr_eq : ((1 # 1) + eps == s / r)%Q).
    { unfold eps. field. lra. }
    assert (H4 : ((2 # 1) * r * C * D < inject_Z (Z.of_nat k0_nat) * eps)%Q).
    { assert (H3 : (M * eps == (2 # 1) * r * C * D)%Q) by (unfold M; field; lra).
      assert (Hm : (M * eps < inject_Z (Z.of_nat k0_nat) * eps)%Q)
        by (apply Qmult_lt_compat_r; [exact Heps | exact Hk0_gt_M]).
      exact (pd_Qlt_of_eq_l _ _ _ (Qeq_sym _ _ H3) Hm). }
    (* Now evaluate the pair-delta elimination at n = k0_nat *)
    pose proof (Hnz k0_nat Hk0_ge1) as [Hnz0].
    pose proof (HB k0_nat Hk0_ge1) as [HB0].
    pose proof (HB (S k0_nat) ltac:(lia)) as [HB1].
    pose proof (Hv k0_nat Hk0_ge1) as [Hv0].
    pose proof (Hv (S k0_nat) ltac:(lia)) as [Hv1].
    pose proof (pd_elim_B_abs_Q A B x k0_nat) as [Helim].
    assert (Hrk_pos : (0 < Qpower r (Z.of_nat k0_nat))%Q) by (apply Qpower_0_lt; exact Hrpos).
    assert (Hrk1_pos : (0 < Qpower r (Z.of_nat (S k0_nat)))%Q) by (apply Qpower_0_lt; exact Hrpos).
    assert (Hsk_pos : (0 < Qpower s (Z.of_nat k0_nat))%Q) by (apply Qpower_0_lt; exact Hspos).
    assert (Hsk1_pos : (0 < Qpower s (Z.of_nat (S k0_nat)))%Q) by (apply Qpower_0_lt; exact Hspos).
    assert (Hs_pow_gt : ((2 # 1) * r * C * D * Qpower r (Z.of_nat k0_nat)
                         < Qpower s (Z.of_nat k0_nat))%Q).
    { assert (Ht_a : ((2 # 1) * r * C * D * Qpower r (Z.of_nat k0_nat)
                      < (inject_Z (Z.of_nat k0_nat) * eps) * Qpower r (Z.of_nat k0_nat))%Q).
      { apply Qmult_lt_compat_r; [exact Hrk_pos | exact H4]. }
      assert (Ht_b : ((inject_Z (Z.of_nat k0_nat) * eps) * Qpower r (Z.of_nat k0_nat)
                      <= ((1 # 1) + inject_Z (Z.of_nat k0_nat) * eps) * Qpower r (Z.of_nat k0_nat))%Q).
      { apply Qmult_le_compat_r; [lra | lra]. }
      assert (Hbase : (((1 # 1) + eps) * r == s)%Q) by (rewrite Hsr_eq; field; lra).
      assert (Hpow_eq : (Qpower ((1 # 1) + eps) (Z.of_nat k0_nat) * Qpower r (Z.of_nat k0_nat)
                         == Qpower s (Z.of_nat k0_nat))%Q).
      { eapply Qeq_trans; [apply Qeq_sym; apply Qmult_power |].
        apply pd_Qpower_wd. exact Hbase. }
      assert (Ht_c : (((1 # 1) + inject_Z (Z.of_nat k0_nat) * eps) * Qpower r (Z.of_nat k0_nat)
                      <= Qpower s (Z.of_nat k0_nat))%Q).
      { eapply Qle_trans; [apply Qmult_le_compat_r; [exact Hbern | lra] |].
        exact (pd_Qle_of_eq _ _ Hpow_eq). }
      assert (Ht_bc : ((inject_Z (Z.of_nat k0_nat) * eps) * Qpower r (Z.of_nat k0_nat)
                       <= Qpower s (Z.of_nat k0_nat))%Q).
      { eapply Qle_trans; [exact Ht_b | exact Ht_c]. }
      exact (Qlt_le_trans _ _ _ Ht_a Ht_bc). }
    assert (Ht_d : ((2 # 1) * r * C * D * (Qpower r (Z.of_nat k0_nat) * / Qpower s (Z.of_nat k0_nat)) < 1)%Q).
    { assert (Hinvs : (0 < / Qpower s (Z.of_nat k0_nat))%Q) by (apply Qinv_lt_0_compat; exact Hsk_pos).
      assert (Hmul : ((2 # 1) * r * C * D * Qpower r (Z.of_nat k0_nat) * / Qpower s (Z.of_nat k0_nat)
                      < Qpower s (Z.of_nat k0_nat) * / Qpower s (Z.of_nat k0_nat))%Q).
      { apply Qmult_lt_compat_r; [exact Hinvs | exact Hs_pow_gt]. }
      assert (Hr_assoc : ((2 # 1) * r * C * D * Qpower r (Z.of_nat k0_nat) * / Qpower s (Z.of_nat k0_nat)
                          == (2 # 1) * r * C * D * (Qpower r (Z.of_nat k0_nat) * / Qpower s (Z.of_nat k0_nat)))%Q)
        by ring.
      assert (Hcancel : (Qpower s (Z.of_nat k0_nat) * / Qpower s (Z.of_nat k0_nat) == 1)%Q)
        by (apply Qmult_inv_r; lra).
      assert (Hmul' : ((2 # 1) * r * C * D * (Qpower r (Z.of_nat k0_nat) * / Qpower s (Z.of_nat k0_nat))
                       < Qpower s (Z.of_nat k0_nat) * / Qpower s (Z.of_nat k0_nat))%Q).
      { exact (pd_Qlt_of_eq_l _ _ _ (Qeq_sym _ _ Hr_assoc) Hmul). }
      exact (pd_Qlt_of_eq_r _ _ _ Hmul' Hcancel). }
    assert (HL0 : (Qabs (pd_lin_val A B x k0_nat) <= D * / Qpower s (Z.of_nat k0_nat))%Q).
    { assert (Hinv : (0 < / Qpower s (Z.of_nat k0_nat))%Q) by (apply Qinv_lt_0_compat; exact Hsk_pos).
      assert (Hm : (Qabs (pd_lin_val A B x k0_nat) * Qpower s (Z.of_nat k0_nat) * / Qpower s (Z.of_nat k0_nat)
                    <= D * / Qpower s (Z.of_nat k0_nat))%Q)
        by (apply Qmult_le_compat_r; [exact Hv0 | lra]).
      assert (Hl : (Qabs (pd_lin_val A B x k0_nat) * Qpower s (Z.of_nat k0_nat) * / Qpower s (Z.of_nat k0_nat)
                    == Qabs (pd_lin_val A B x k0_nat))%Q)
        by (apply (pd_Qmul_div_cancel (Qabs (pd_lin_val A B x k0_nat)) (Qpower s (Z.of_nat k0_nat))); lra).
      exact (pd_Qle_eq_l (Qabs (pd_lin_val A B x k0_nat)) _ _ (Qeq_sym _ _ Hl) Hm). }
  assert (HL1 : (Qabs (pd_lin_val A B x (S k0_nat)) <= D * / Qpower s (Z.of_nat k0_nat))%Q).
  { assert (Hinv : (0 < / Qpower s (Z.of_nat (S k0_nat)))%Q) by (apply Qinv_lt_0_compat; exact Hsk1_pos).
    assert (Hm : (Qabs (pd_lin_val A B x (S k0_nat)) * Qpower s (Z.of_nat (S k0_nat)) * / Qpower s (Z.of_nat (S k0_nat))
                  <= D * / Qpower s (Z.of_nat (S k0_nat)))%Q)
      by (apply Qmult_le_compat_r; [exact Hv1 | lra]).
    assert (Hl : (Qabs (pd_lin_val A B x (S k0_nat)) * Qpower s (Z.of_nat (S k0_nat)) * / Qpower s (Z.of_nat (S k0_nat))
                  == Qabs (pd_lin_val A B x (S k0_nat)))%Q)
      by (apply (pd_Qmul_div_cancel (Qabs (pd_lin_val A B x (S k0_nat))) (Qpower s (Z.of_nat (S k0_nat)))); lra).
    assert (Hm' : (Qabs (pd_lin_val A B x (S k0_nat)) <= D * / Qpower s (Z.of_nat (S k0_nat)))%Q)
      by exact (pd_Qle_eq_l (Qabs (pd_lin_val A B x (S k0_nat))) _ _ (Qeq_sym _ _ Hl) Hm).
    assert (Hmono : (/ Qpower s (Z.of_nat (S k0_nat)) <= / Qpower s (Z.of_nat k0_nat))%Q).
    { apply pd_Qmult_le_inv_pos; [exact Hsk_pos |].
      assert (Heq : (Qpower s (Z.of_nat k0_nat) * s == Qpower s (Z.of_nat (S k0_nat)))%Q).
      { transitivity (s * Qpower s (Z.of_nat k0_nat))%Q;
          [apply Qmult_comm | exact (Qeq_sym _ _ (pd_Qpower_S s k0_nat))]. }
      assert (Hle1 : (Qpower s (Z.of_nat k0_nat) <= Qpower s (Z.of_nat k0_nat) * s)%Q).
      { assert (H2 : (Qpower s (Z.of_nat k0_nat) * (1 # 1) <= Qpower s (Z.of_nat k0_nat) * s)%Q)
          by (apply pd_Qmult_le_compat_l; [lra | lra]).
        exact (pd_Qle_eq_l (Qpower s (Z.of_nat k0_nat)) _ _ (Qeq_sym _ _ (Qmult_1_r _)) H2). }
      exact (pd_Qle_eq_r (Qpower s (Z.of_nat k0_nat)) _ _ Hle1 Heq). }
    set (t1 := Qabs (pd_lin_val A B x (S k0_nat))) in *.
    set (t2 := D * / Qpower s (Z.of_nat (S k0_nat))) in *.
    exact (Qle_trans t1 t2 _ Hm' (pd_Qmult_le_compat_l (/ Qpower s (Z.of_nat (S k0_nat))) (/ Qpower s (Z.of_nat k0_nat)) D Hmono ltac:(lra))). }
  (* Combine at k0_nat: 1 <= C*D*(r/s)^k0 * (r + r/s) < 1/(2*r) * (r + r/s) < 1 *)
  assert (Hrk1_eq : (Qpower r (Z.of_nat (S k0_nat)) == r * Qpower r (Z.of_nat k0_nat))%Q)
    by exact (pd_Qpower_S r k0_nat).
  assert (Hterm1 : (inject_Z (Z.abs (B (S k0_nat))) * Qabs (pd_lin_val A B x k0_nat)
                    <= C * D * (Qpower r (Z.of_nat k0_nat) * / Qpower s (Z.of_nat k0_nat)) * r)%Q).
  { assert (Ha : (inject_Z (Z.abs (B (S k0_nat))) * Qabs (pd_lin_val A B x k0_nat)
                  <= (C * Qpower r (Z.of_nat (S k0_nat))) * (D * / Qpower s (Z.of_nat k0_nat)))%Q).
    { apply pd_Qmult_le_both; [exact HB1 | exact HL0 | apply pd_inject_Z_nonneg; lia | apply Qabs_nonneg]. }
    assert (Ha' : (inject_Z (Z.abs (B (S k0_nat))) * Qabs (pd_lin_val A B x k0_nat)
                   <= (C * (r * Qpower r (Z.of_nat k0_nat))) * (D * / Qpower s (Z.of_nat k0_nat)))%Q).
    { assert (Hrk1_sub : (C * Qpower r (Z.of_nat (S k0_nat)) * (D * / Qpower s (Z.of_nat k0_nat))
                          == (C * (r * Qpower r (Z.of_nat k0_nat))) * (D * / Qpower s (Z.of_nat k0_nat)))%Q)
        by (rewrite Hrk1_eq; reflexivity).
      exact (pd_Qle_eq_r _ _ _ Ha Hrk1_sub). }
    assert (Hre : ((C * (r * Qpower r (Z.of_nat k0_nat))) * (D * / Qpower s (Z.of_nat k0_nat))
                   == C * D * (Qpower r (Z.of_nat k0_nat) * / Qpower s (Z.of_nat k0_nat)) * r)%Q) by ring.
    exact (pd_Qle_eq_r _ _ _ Ha' Hre). }
  assert (Hterm2 : (inject_Z (Z.abs (B k0_nat)) * Qabs (pd_lin_val A B x (S k0_nat))
                    <= C * D * (Qpower r (Z.of_nat k0_nat) * / Qpower s (Z.of_nat k0_nat)))%Q).
  { assert (Ha : (inject_Z (Z.abs (B k0_nat)) * Qabs (pd_lin_val A B x (S k0_nat))
                  <= (C * Qpower r (Z.of_nat k0_nat)) * (D * / Qpower s (Z.of_nat k0_nat)))%Q).
    { apply pd_Qmult_le_both; [exact HB0 | exact HL1 | apply pd_inject_Z_nonneg; lia | apply Qabs_nonneg]. }
    assert (Hre : ((C * Qpower r (Z.of_nat k0_nat)) * (D * / Qpower s (Z.of_nat k0_nat))
                   == C * D * (Qpower r (Z.of_nat k0_nat) * / Qpower s (Z.of_nat k0_nat)))%Q) by ring.
    exact (pd_Qle_eq_r _ _ _ Ha Hre). }
  assert (Hrs_lt2r : (r + (1 # 1) < (2 # 1) * r)%Q) by lra.
  assert (Hpos_sr : (0 < Qpower r (Z.of_nat k0_nat) * / Qpower s (Z.of_nat k0_nat))%Q).
  { assert (Hi : (0 < / Qpower s (Z.of_nat k0_nat))%Q) by (apply Qinv_lt_0_compat; exact Hsk_pos).
    apply Qmult_lt_0_compat; [exact Hrk_pos | exact Hi]. }
  assert (Hz1 : (inject_Z 1 <= inject_Z (Z.abs (pd_det A B k0_nat)))%Q).
  { unfold Qle, inject_Z. simpl. lia. }
  change (inject_Z 1) with (1 # 1) in Hz1.
  assert (Hbig : ((1 # 1) <= C * D * ((2 # 1) * r) * (Qpower r (Z.of_nat k0_nat) * / Qpower s (Z.of_nat k0_nat)))%Q).
  { set (K := C * D * (Qpower r (Z.of_nat k0_nat) * / Qpower s (Z.of_nat k0_nat))) in *.
    assert (HCDpos : (0 < C * D)%Q) by (apply Qmult_lt_0_compat; [exact HC | exact HD]).
    assert (Hsc : (0 < K)%Q).
    { unfold K. apply Qmult_lt_0_compat; [exact HCDpos | exact Hpos_sr]. }
    assert (Hsum_ab : ((1 # 1) <= K * (r + (1 # 1)))%Q).
    { assert (Hdist : (K * r + K == K * (r + (1 # 1)))%Q) by ring.
      eapply pd_Qle_eq_r; [| exact Hdist]. lra. }
    assert (Hlt2 : (K * (r + (1 # 1)) < K * ((2 # 1) * r))%Q)
      by (apply pd_Qmult_lt_compat_l; [exact Hrs_lt2r | exact Hsc]).
    assert (Hcomb : ((1 # 1) <= K * ((2 # 1) * r))%Q) by lra.
    assert (Hcomm : (K * ((2 # 1) * r) == C * D * ((2 # 1) * r) * (Qpower r (Z.of_nat k0_nat) * / Qpower s (Z.of_nat k0_nat)))%Q)
      by (unfold K; ring).
    exact (pd_Qle_eq_r _ _ _ Hcomb Hcomm). }
  assert (Hcomm2 : (C * D * ((2 # 1) * r) * (Qpower r (Z.of_nat k0_nat) * / Qpower s (Z.of_nat k0_nat))
                    == (2 # 1) * r * C * D * (Qpower r (Z.of_nat k0_nat) * / Qpower s (Z.of_nat k0_nat)))%Q) by ring.
  assert (Hlt_fin : (C * D * ((2 # 1) * r) * (Qpower r (Z.of_nat k0_nat) * / Qpower s (Z.of_nat k0_nat)) < 1)%Q).
  { exact (pd_Qlt_of_eq_l _ _ _ Hcomm2 Ht_d). }
  lra.
  - exact Hsr.
(* GRADE: T *) Defined.

(* ------------------------------------------------------------------------- *)
(* Quotient / Diophantine approximation twin of pair-delta cap:              *)
(*   |A n / B n - A (S n) / B (S n)| == |delta n| / (|B n| * |B (S n)|)      *)
(*   ==> 2^(-sigma*(2n+1)-1) <= max(|x + A n / B n|, |x + A (S n) / B (S n)|)*)
(* ------------------------------------------------------------------------- *)

Theorem pd_quot_det_eq : forall (A B : nat -> Z) (n : nat),
  ~ (inject_Z (B n) == 0)%Q ->
  ~ (inject_Z (B (S n)) == 0)%Q ->
  piu_mu_QeqT
    (inject_Z (A n) / inject_Z (B n) - inject_Z (A (S n)) / inject_Z (B (S n)))%Q
    (inject_Z (pd_det A B n) / (inject_Z (B n) * inject_Z (B (S n)))).
Proof.
  intros A B n Hbn Hbsn.
  apply piu_mu_QeqT_i.
  rewrite pd_inject_Z_det. field. split; assumption.
(* GRADE: M *) Defined.

Theorem pd_quot_pair_lb_B : forall (A B : nat -> Z) (x : Q) (n : nat),
  piu_mu_ZleT 1 (Z.abs (pd_det A B n)) ->
  piu_mu_ZleT 1 (Z.abs (B n)) ->
  piu_mu_ZleT 1 (Z.abs (B (S n))) ->
  piu_mu_QleT
    ((1 # 1) / ((2 # 1) * inject_Z (Z.abs (B n)) * inject_Z (Z.abs (B (S n)))))
    (pd_maxQ (Qabs (x + inject_Z (A n) / inject_Z (B n)))
             (Qabs (x + inject_Z (A (S n)) / inject_Z (B (S n))))).
Proof.
  intros A B x n Hdet Hbn Hbsn.
  destruct Hdet as [Hdet]. destruct Hbn as [Hbn]. destruct Hbsn as [Hbsn].
  assert (HbnQ : (0 < inject_Z (Z.abs (B n)))%Q) by (apply pd_inject_Z_pos; lia).
  assert (HbsnQ : (0 < inject_Z (Z.abs (B (S n))))%Q) by (apply pd_inject_Z_pos; lia).
  assert (Hbnz : ~ (inject_Z (B n) == 0)%Q).
  { assert (H : (Z.abs (B n) <> 0)%Z) by lia.
    assert (Heq : (inject_Z (B n) == 0)%Q -> (B n = 0)%Z).
    { unfold Qeq, inject_Z. simpl. destruct (B n); simpl; lia. }
    unfold Qeq, inject_Z. simpl. destruct (B n); simpl; lia. }
  assert (Hbsnz : ~ (inject_Z (B (S n)) == 0)%Q).
  { unfold Qeq, inject_Z. simpl. destruct (B (S n)); simpl; lia. }
  destruct (pd_quot_det_eq A B n Hbnz Hbsnz) as [Hqeq].
  set (e1 := Qabs (x + inject_Z (A n) / inject_Z (B n))) in *.
  set (e2 := Qabs (x + inject_Z (A (S n)) / inject_Z (B (S n)))) in *.
  set (mx := pd_maxQ e1 e2) in *.
  assert (Hdiff : (inject_Z (A n) / inject_Z (B n) - inject_Z (A (S n)) / inject_Z (B (S n))
                   == (x + inject_Z (A n) / inject_Z (B n)) - (x + inject_Z (A (S n)) / inject_Z (B (S n))))%Q)
    by ring.
  assert (H1 : (inject_Z (Z.abs (pd_det A B n)) / (inject_Z (Z.abs (B n)) * inject_Z (Z.abs (B (S n))))
                <= e1 + e2)%Q).
  { assert (Htri0 : (Qabs ((x + inject_Z (A n) / inject_Z (B n)) - (x + inject_Z (A (S n)) / inject_Z (B (S n))))
                     <= e1 + e2)%Q).
    { unfold e1, e2.
      exact (pd_Qabs_sub_le (x + inject_Z (A n) / inject_Z (B n))%Q
                            (x + inject_Z (A (S n)) / inject_Z (B (S n)))%Q). }
    assert (Habs_diff : (Qabs (inject_Z (A n) / inject_Z (B n) - inject_Z (A (S n)) / inject_Z (B (S n)))
                         == Qabs ((x + inject_Z (A n) / inject_Z (B n)) - (x + inject_Z (A (S n)) / inject_Z (B (S n)))))%Q)
      by exact (pd_Qabs_wd _ _ Hdiff).
    assert (Htri : (Qabs (inject_Z (A n) / inject_Z (B n) - inject_Z (A (S n)) / inject_Z (B (S n)))
                    <= e1 + e2)%Q)
      by exact (pd_Qle_eq_l _ _ (e1 + e2)%Q Habs_diff Htri0).
    assert (Habs_eq : (Qabs (inject_Z (A n) / inject_Z (B n) - inject_Z (A (S n)) / inject_Z (B (S n)))
                       == Qabs (inject_Z (pd_det A B n) / (inject_Z (B n) * inject_Z (B (S n)))))%Q)
      by exact (pd_Qabs_wd _ _ Hqeq).
    assert (Hqabs_tri : (Qabs (inject_Z (pd_det A B n) / (inject_Z (B n) * inject_Z (B (S n)))) <= e1 + e2)%Q).
    { exact (pd_Qle_eq_l
               (Qabs (inject_Z (pd_det A B n) / (inject_Z (B n) * inject_Z (B (S n)))))
               (Qabs (inject_Z (A n) / inject_Z (B n) - inject_Z (A (S n)) / inject_Z (B (S n))))
               ((e1 + e2)%Q) (Qeq_sym _ _ Habs_eq) Htri). }
    assert (Hqabs_eq : (Qabs (inject_Z (pd_det A B n) / (inject_Z (B n) * inject_Z (B (S n))))
                        == inject_Z (Z.abs (pd_det A B n)) / (inject_Z (Z.abs (B n)) * inject_Z (Z.abs (B (S n)))))%Q).
    { apply (Qeq_trans _ (Qabs (inject_Z (pd_det A B n)) / Qabs (inject_Z (B n) * inject_Z (B (S n))))).
      - exact (pd_Qabs_div _ _).
      - apply (Qeq_trans _ (inject_Z (Z.abs (pd_det A B n)) / Qabs (inject_Z (B n) * inject_Z (B (S n))))).
        + apply (pd_Qdiv_wd _ _ _ _ (pd_Qabs_inject_Z (pd_det A B n)) (Qeq_refl _)).
        + apply (pd_Qdiv_wd _ _ _ _ (Qeq_refl _)).
          apply (Qeq_trans _ (Qabs (inject_Z (B n)) * Qabs (inject_Z (B (S n))))).
          * exact (Qabs_Qmult _ _).
          * apply (Qeq_trans _ (inject_Z (Z.abs (B n)) * Qabs (inject_Z (B (S n))))).
            -- exact (pd_Qmult_wd _ _ _ _ (pd_Qabs_inject_Z (B n)) (Qeq_refl _)).
            -- exact (pd_Qmult_wd _ _ _ _ (Qeq_refl _) (pd_Qabs_inject_Z (B (S n)))). }
    exact (pd_Qle_eq_l
             (inject_Z (Z.abs (pd_det A B n)) / (inject_Z (Z.abs (B n)) * inject_Z (Z.abs (B (S n)))))
             (Qabs (inject_Z (pd_det A B n) / (inject_Z (B n) * inject_Z (B (S n)))))
             ((e1 + e2)%Q) (Qeq_sym _ _ Hqabs_eq) Hqabs_tri). }
  assert (Hge1 : ((1 # 1) * / (inject_Z (Z.abs (B n)) * inject_Z (Z.abs (B (S n)))) <= e1 + e2)%Q).
  { assert (Hz1 : ((1 # 1) <= inject_Z (Z.abs (pd_det A B n)))%Q).
    { unfold Qle, inject_Z. simpl. lia. }
    assert (Hdenpos : (0 < inject_Z (Z.abs (B n)) * inject_Z (Z.abs (B (S n))))%Q)
      by (apply Qmult_lt_0_compat; assumption).
    assert (Hi : (0 < / (inject_Z (Z.abs (B n)) * inject_Z (Z.abs (B (S n)))))%Q)
      by (apply Qinv_lt_0_compat; exact Hdenpos).
    assert (Hm : ((1 # 1) * / (inject_Z (Z.abs (B n)) * inject_Z (Z.abs (B (S n))))
                  <= inject_Z (Z.abs (pd_det A B n)) * / (inject_Z (Z.abs (B n)) * inject_Z (Z.abs (B (S n)))))%Q)
      by (apply Qmult_le_compat_r; [exact Hz1 | lra]).
    exact (Qle_trans _ _ _ Hm H1). }
  assert (He1 : (e1 <= mx)%Q) by (destruct (pd_maxQ_ge_l e1 e2) as [H]; exact H).
  assert (He2 : (e2 <= mx)%Q) by (destruct (pd_maxQ_ge_r e1 e2) as [H]; exact H).
  assert (Hsum2 : ((1 # 1) / (inject_Z (Z.abs (B n)) * inject_Z (Z.abs (B (S n)))) <= (2 # 1) * mx)%Q).
  { unfold Qdiv in *. lra. }
  apply piu_mu_QleT_i.
  unfold Qdiv in *.
  assert (Hge1' : ((1 # 1) * / (inject_Z (Z.abs (B n)) * inject_Z (Z.abs (B (S n)))) <= e1 + e2)%Q)
    by (unfold Qdiv in Hge1; exact Hge1).
  clear Hge1. rename Hge1' into Hge1.
  unfold Qdiv in Hsum2.
  assert (Hinv2 : (0 < / (2 # 1))%Q) by (apply Qinv_lt_0_compat; lra).
  assert (Hstep : ((1 # 1) * / (inject_Z (Z.abs (B n)) * inject_Z (Z.abs (B (S n)))) * / (2 # 1)
                   <= ((2 # 1) * mx) * / (2 # 1))%Q)
    by (apply Qmult_le_compat_r; [exact Hsum2 | lra]).
  assert (Hl : ((1 # 1) * / (inject_Z (Z.abs (B n)) * inject_Z (Z.abs (B (S n)))) * / (2 # 1)
                == (1 # 1) * / ((2 # 1) * inject_Z (Z.abs (B n)) * inject_Z (Z.abs (B (S n)))))%Q).
  { assert (Hnz2 : ~ ((2 # 1) == 0)%Q) by lra.
    assert (HnzB : ~ (inject_Z (Z.abs (B n)) == 0)%Q) by lra.
    assert (HnzBs : ~ (inject_Z (Z.abs (B (S n))) == 0)%Q) by lra.
    field. repeat split; assumption. }
  assert (Hr : (((2 # 1) * mx) * / (2 # 1) == mx)%Q) by (apply (pd_Qmul_div_cancel_l (2 # 1) mx); lra).
  exact (pd_Qle_compat _ _ _ _ (Qeq_sym _ _ Hl) Hstep Hr).
(* GRADE: T *) Defined.

Theorem pd_quot_pair_cap_pow2 : forall (A B : nat -> Z) (sigma : nat) (x : Q) (n : nat),
  piu_mu_ZleT 1 (Z.abs (pd_det A B n)) ->
  piu_mu_ZleT 1 (Z.abs (B n)) ->
  piu_mu_ZleT 1 (Z.abs (B (S n))) ->
  piu_mu_ZleT (Z.abs (B n)) (2 ^ Z.of_nat (sigma * n))%Z ->
  piu_mu_ZleT (Z.abs (B (S n))) (2 ^ Z.of_nat (sigma * S n))%Z ->
  piu_mu_QleT
    (pd_pow2Q_neg (sigma * (2 * n + 1) + 1))
    (pd_maxQ (Qabs (x + inject_Z (A n) / inject_Z (B n)))
             (Qabs (x + inject_Z (A (S n)) / inject_Z (B (S n))))).
Proof.
  intros A B sigma x n Hdet Hbn1 Hbsn1 HBn HBsn.
  destruct HBn as [HBn]. destruct HBsn as [HBsn].
  destruct (pd_quot_pair_lb_B A B x n Hdet Hbn1 Hbsn1) as [Hlb].
  set (mx := pd_maxQ (Qabs (x + inject_Z (A n) / inject_Z (B n)))
                     (Qabs (x + inject_Z (A (S n)) / inject_Z (B (S n))))) in *.
  assert (HbnQ : (inject_Z (Z.abs (B n)) <= pd_pow2Q_pos (sigma * n))%Q).
  { unfold pd_pow2Q_pos, Qle, inject_Z. cbn [Qnum Qden]. rewrite pd_pow2_nat_Z, !Z.mul_1_r. exact HBn. }
  assert (HbsnQ : (inject_Z (Z.abs (B (S n))) <= pd_pow2Q_pos (sigma * S n))%Q).
  { unfold pd_pow2Q_pos, Qle, inject_Z. cbn [Qnum Qden]. rewrite pd_pow2_nat_Z, !Z.mul_1_r. exact HBsn. }
  assert (Hbn_pos : (0 < inject_Z (Z.abs (B n)))%Q).
  { destruct Hbn1 as [H1]. apply pd_inject_Z_pos.
    exact (Z.lt_le_trans 0%Z 1%Z (Z.abs (B n)) ltac:(lia) H1). }
  assert (Hbsn_pos : (0 < inject_Z (Z.abs (B (S n))))%Q).
  { destruct Hbsn1 as [H1]. apply pd_inject_Z_pos.
    exact (Z.lt_le_trans 0%Z 1%Z (Z.abs (B (S n))) ltac:(lia) H1). }
  assert (Hden : ((2 # 1) * inject_Z (Z.abs (B n)) * inject_Z (Z.abs (B (S n)))
                  <= pd_pow2Q_pos (sigma * (2 * n + 1) + 1))%Q).
  { destruct (pd_pow2Q_pos_add (sigma * n) (sigma * S n)) as [Hadd].
    assert (Hmul_eq : (sigma * n + sigma * S n = sigma * (2 * n + 1))%nat) by lia.
    assert (Hmul2 : (inject_Z (Z.abs (B n)) * inject_Z (Z.abs (B (S n)))
                     <= pd_pow2Q_pos (sigma * n + sigma * S n))%Q).
    { eapply pd_Qle_eq_r; [| symmetry; exact Hadd].
      apply pd_Qmult_le_both;
        [exact HbnQ | exact HbsnQ | apply pd_inject_Z_nonneg, Z.abs_nonneg | apply pd_inject_Z_nonneg, Z.abs_nonneg]. }
    assert (Hmul2' : (inject_Z (Z.abs (B n)) * inject_Z (Z.abs (B (S n)))
                      <= pd_pow2Q_pos (sigma * (2 * n + 1)))%Q).
    { rewrite <- Hmul_eq. exact Hmul2. }
    destruct (pd_pow2Q_pos_S (sigma * (2 * n + 1))) as [HS].
    replace (sigma * (2 * n + 1) + 1)%nat with (S (sigma * (2 * n + 1))) by lia.
    assert (H2a : ((2 # 1) * inject_Z (Z.abs (B n)) * inject_Z (Z.abs (B (S n)))
                   == (2 # 1) * (inject_Z (Z.abs (B n)) * inject_Z (Z.abs (B (S n)))))%Q) by ring.
    eapply pd_Qle_eq_l; [exact H2a |].
    eapply pd_Qle_eq_r; [| symmetry; exact HS].
    apply pd_Qmult_le_compat_l; [exact Hmul2' | lra]. }
  apply piu_mu_QleT_i.
  assert (Hpden : (0 < pd_pow2Q_pos (sigma * (2 * n + 1) + 1))%Q).
  { destruct (pd_pow2Q_pos_gt0 (sigma * (2 * n + 1) + 1)) as [H]. exact H. }
  assert (Hden_pos : (0 < (2 # 1) * inject_Z (Z.abs (B n)) * inject_Z (Z.abs (B (S n))))%Q)
    by (apply Qmult_lt_0_compat; [apply Qmult_lt_0_compat; [lra | exact Hbn_pos] | exact Hbsn_pos]).
  assert (Hinv1 : (/ pd_pow2Q_pos (sigma * (2 * n + 1) + 1)
                   <= / ((2 # 1) * inject_Z (Z.abs (B n)) * inject_Z (Z.abs (B (S n)))))%Q).
  { apply pd_Qmult_le_inv_pos; [exact Hden_pos | exact Hden]. }
  assert (Heq : (pd_pow2Q_neg (sigma * (2 * n + 1) + 1)
                 == / pd_pow2Q_pos (sigma * (2 * n + 1) + 1))%Q).
  { symmetry. apply pd_pow2Q_inv_pos_eq_neg. }
  eapply pd_Qle_eq_l; [exact Heq |].
  unfold Qdiv in Hlb. lra.
(* GRADE: T *) Defined.

(* ========================================================================= *)
(* Section 3. Exact ZZ2020 headroom and pure-integrality dead-end face       *)
(*            (consuming piu_zz_constants.v verbatim).                       *)
(* ========================================================================= *)

Definition pd_sigma_bit : Q := piu_zzc_sigma / piu_zzc_ln2.
Definition pd_tau_bit : Q := piu_zzc_tau / piu_zzc_ln2.
Definition pd_headroom_ratio : Q := piu_zzc_tau / piu_zzc_sigma.
Definition pd_headroom_slack : Q := piu_zzc_sigma - piu_zzc_tau.
Definition pd_headroom_slack_bit : Q := pd_sigma_bit - pd_tau_bit.

(* LOCK-8 Door-B target threshold sigma_eff = 11.5948608805 (Delta_mu = 0.01). *)
Definition pd_sigma_eff_lock8 : Q := (115948608805 # 10000000000).
Definition pd_sigma_eff_bit : Q := pd_sigma_eff_lock8 / piu_zzc_ln2.
Definition pd_headroom_ratio_eff : Q := piu_zzc_tau / pd_sigma_eff_lock8.
Definition pd_delta_sigma_lock8 : Q := piu_zzc_sigma - pd_sigma_eff_lock8.

(* Algebraic base-invariance theorem: the headroom ratio tau/sigma is identical
   in natural-log scale and base-2 bit scale (for any nonzero ln2, sigma). *)
Theorem pd_headroom_base_invariant : forall (sg tg l2 : Q),
  ~ (sg == 0)%Q -> ~ (l2 == 0)%Q ->
  piu_mu_QeqT ((tg / l2) / (sg / l2)) (tg / sg).
Proof.
  intros sg tg l2 Hsg Hl2.
  apply piu_mu_QeqT_i.
  field. split; assumption.
(* GRADE: M *) Defined.

(* Exact 12-digit and coarse rational brackets via vm_compute on piu_zz_constants. *)
Example pd_sigma_bracket_12 :
  Qle_bool (11613890045331 # 1000000000000) piu_zzc_sigma = true /\
  Qle_bool piu_zzc_sigma (11613890045332 # 1000000000000) = true.
Proof. split; vm_compute; reflexivity. (* GRADE: C *) Defined.

Example pd_tau_bracket_12 :
  Qle_bool (1902916485599 # 1000000000000) piu_zzc_tau = true /\
  Qle_bool piu_zzc_tau (1902916485600 # 1000000000000) = true.
Proof. split; vm_compute; reflexivity. (* GRADE: C *) Defined.

Example pd_headroom_bracket_12 :
  Qle_bool (163848329730 # 1000000000000) pd_headroom_ratio = true /\
  Qle_bool pd_headroom_ratio (163848329731 # 1000000000000) = true.
Proof. split; vm_compute; reflexivity. (* GRADE: C *) Defined.

Example pd_headroom_bracket_4 :
  Qle_bool (1638 # 10000) pd_headroom_ratio = true /\
  Qle_bool pd_headroom_ratio (1639 # 10000) = true.
Proof. split; vm_compute; reflexivity. (* GRADE: C *) Defined.

(* LOCK-8 B3 pure-integrality dead-end quantitative verdict:
   tau/sigma < 1/6, 6*tau < sigma, and even at Door-B sigma_eff_lock8, 6*tau < sigma_eff. *)
Theorem pd_b3_deadend_verdict :
  piu_mu_and3
    (piu_mu_QltT pd_headroom_ratio (1 # 6))
    (piu_mu_QltT ((6 # 1) * piu_zzc_tau) piu_zzc_sigma)
    (piu_mu_QltT ((6 # 1) * piu_zzc_tau) pd_sigma_eff_lock8).
Proof.
  repeat constructor; unfold pd_headroom_ratio, pd_sigma_eff_lock8, Qlt;
    vm_compute; reflexivity.
(* GRADE: T *) Defined.

Example pd_sigma_bit_bracket_12 :
  Qle_bool (16 # 1) pd_sigma_bit = true /\
  Qle_bool pd_sigma_bit (17 # 1) = true /\
  Qle_bool (16755301573828 # 1000000000000) pd_sigma_bit = true /\
  Qle_bool pd_sigma_bit (16755301573829 # 1000000000000) = true.
Proof. repeat split; vm_compute; reflexivity. (* GRADE: C *) Defined.

Example pd_tau_bit_bracket_12 :
  Qle_bool (2 # 1) pd_tau_bit = true /\
  Qle_bool pd_tau_bit (3 # 1) = true /\
  Qle_bool (2745328177000 # 1000000000000) pd_tau_bit = true /\
  Qle_bool pd_tau_bit (2745328177001 # 1000000000000) = true.
Proof. repeat split; vm_compute; reflexivity. (* GRADE: C *) Defined.

Example pd_headroom_slack_bracket_12 :
  Qle_bool (9710973559731 # 1000000000000) pd_headroom_slack = true /\
  Qle_bool pd_headroom_slack (9710973559732 # 1000000000000) = true.
Proof. split; vm_compute; reflexivity. (* GRADE: C *) Defined.

Example pd_headroom_slack_bit_bracket_12 :
  Qle_bool (14 # 1) pd_headroom_slack_bit = true /\
  Qle_bool (14009973396827 # 1000000000000) pd_headroom_slack_bit = true /\
  Qle_bool pd_headroom_slack_bit (14009973396828 # 1000000000000) = true.
Proof. repeat split; vm_compute; reflexivity. (* GRADE: C *) Defined.

Example pd_ratio_eff_bracket_12 :
  Qle_bool (164117233075 # 1000000000000) pd_headroom_ratio_eff = true /\
  Qle_bool pd_headroom_ratio_eff (164117233076 # 1000000000000) = true.
Proof. split; vm_compute; reflexivity. (* GRADE: C *) Defined.

Example pd_delta_sig_eff_bracket_12 :
  Qle_bool (19029164831 # 1000000000000) pd_delta_sigma_lock8 = true /\
  Qle_bool pd_delta_sigma_lock8 (19029164832 # 1000000000000) = true.
Proof. split; vm_compute; reflexivity. (* GRADE: C *) Defined.

Example pd_mu223_bracket_12 :
  Qle_bool (7103205334137 # 1000000000000) piu_zzc_mu_223 = true /\
  Qle_bool piu_zzc_mu_223 (7103205334138 # 1000000000000) = true.
Proof. split; vm_compute; reflexivity. (* GRADE: C *) Defined.

Example pd_sigma_eff_bit_bracket_12 :
  Qle_bool (16727848292094 # 1000000000000) pd_sigma_eff_bit = true /\
  Qle_bool pd_sigma_eff_bit (16727848292095 # 1000000000000) = true.
Proof. split; vm_compute; reflexivity. (* GRADE: C *) Defined.

Definition pd_headroom_bundle_check : bool :=
  andb (pd_Qlt_bool (163848329730 # 1000000000000) pd_headroom_ratio)
  (andb (pd_Qlt_bool pd_headroom_ratio (163848329731 # 1000000000000))
  (andb (pd_Qlt_bool pd_headroom_ratio (1 # 6))
  (andb (pd_Qlt_bool ((6 # 1) * piu_zzc_tau) piu_zzc_sigma)
  (andb (pd_Qlt_bool ((6 # 1) * piu_zzc_tau) pd_sigma_eff_lock8)
  (andb (pd_Qlt_bool (16 # 1) pd_sigma_bit)
  (andb (pd_Qlt_bool pd_sigma_bit (17 # 1))
  (andb (pd_Qlt_bool (2 # 1) pd_tau_bit)
  (andb (pd_Qlt_bool pd_tau_bit (3 # 1))
  (andb (pd_Qlt_bool (14 # 1) pd_headroom_slack_bit)
        (pd_Qlt_bool (9 # 1) pd_headroom_slack)))))))))).

Example pd_headroom_bundle_ok : pd_headroom_bundle_check = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Defined.

(* ========================================================================= *)
(* Section 4. Full 39-row vm_compute certificate battery (planb3_g1_calib)   *)
(*            and total-carrier ab_def bridge (planb4_g1_A/B, sl4_delta).    *)
(* ========================================================================= *)

Definition pd_delta_fz (n : nat) : Z := pd_det planb3_g1_A planb3_g1_B n.

Definition pd_in_range (lo hi n : nat) : bool :=
  andb (lo <=? n) (n <=? hi).

Fixpoint pd_for_range (lo hi : nat) (f : nat -> bool) : bool :=
  match hi with
  | O => true
  | S m => andb (pd_for_range lo m f) (implb (lo <=? S m) (f (S m)))
  end.

Lemma pd_for_range_correct : forall lo hi f,
  (1 <= lo)%nat ->
  pd_for_range lo hi f = true ->
  forall n : nat, (lo <= n <= hi)%nat -> f n = true.
Proof.
  intros lo hi f Hlo Hok.
  induction hi as [| hi IH]; intros n Hn.
  - lia.
  - simpl in Hok. apply andb_prop in Hok as [Hprev Hcur].
    destruct (Nat.eq_dec n (S hi)) as [Heq | Hne].
    + subst n. apply (proj1 (implb_true_iff _ _) Hcur). apply Nat.leb_le. lia.
    + apply IH; [exact Hprev | lia].
(* GRADE: M *) Defined.

(* 4.1. 39/39 frozen-table nonzero determinant battery. *)
Definition pd_fz_nz_at (n : nat) : bool := negb (Z.eqb (pd_delta_fz n) 0).

Example pd_fz_nz_1_39_ok : pd_for_range 1 39 pd_fz_nz_at = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Defined.

(* 4.2. Sign-aware 2-adic valuation pd_v2 (handles both Zpos and Zneg).
   Note: upstream piu_zz_constants.zz_v2 matches Zpos only (returns 0 on Zneg),
   whereas frozen determinants delta_fz 10..39 are negative; pd_v2 computes the
   exact 2-adic valuation across all signs and agrees with zz_v2_pos on Zpos. *)
Fixpoint pd_v2_pos (p : positive) : nat :=
  match p with
  | xO q => S (pd_v2_pos q)
  | _ => O
  end.

Definition pd_v2 (z : Z) : nat :=
  match z with
  | Zpos p => pd_v2_pos p
  | Zneg p => pd_v2_pos p
  | Z0 => O
  end.

Lemma pd_v2_pos_eq_zz : forall p : positive, pd_v2_pos p = zz_v2_pos p.
Proof.
  intro p. reflexivity.
(* GRADE: M *) Defined.

(* 39/39 2-adic valuation floor battery: v2(delta_fz n) >= 10. *)
Definition pd_fz_v2_ge10_at (n : nat) : bool := (10 <=? pd_v2 (pd_delta_fz n))%nat.

Example pd_fz_v2_ge10_1_39_ok : pd_for_range 1 39 pd_fz_v2_ge10_at = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Defined.

Example pd_zz_v2_neg_pin :
  zz_v2 (pd_delta_fz 10) = 0%nat /\ pd_v2 (pd_delta_fz 10) = 30%nat.
Proof. split; vm_compute; reflexivity. (* GRADE: C *) Defined.

(* 4.3. 40/40 coefficient growth batteries: |B n| <= 2^(17*n), |A n| <= 2^(18*n). *)
Definition pd_fz_B_le_2p17_at (n : nat) : bool :=
  Z.leb (Z.abs (planb3_g1_B n)) (2 ^ Z.of_nat (17 * n))%Z.

Definition pd_fz_A_le_2p18_at (n : nat) : bool :=
  Z.leb (Z.abs (planb3_g1_A n)) (2 ^ Z.of_nat (18 * n))%Z.

Definition pd_fz_A_le_2p17_ne5_at (n : nat) : bool :=
  if Nat.eqb n 5 then true
  else Z.leb (Z.abs (planb3_g1_A n)) (2 ^ Z.of_nat (17 * n))%Z.

Example pd_fz_B_le_2p17_1_40_ok : pd_for_range 1 40 pd_fz_B_le_2p17_at = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Defined.

Example pd_fz_A_le_2p18_1_40_ok : pd_for_range 1 40 pd_fz_A_le_2p18_at = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Defined.

Example pd_fz_A_le_2p17_except5_ok : pd_for_range 1 40 pd_fz_A_le_2p17_ne5_at = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Defined.

(* Exact witness of the documented planb3_g1_calib.v:14 Hcoef@17 n=5 A-side tension. *)
Example pd_fz_A5_tension_pin :
  (2 ^ 85 < Z.abs (planb3_g1_A 5))%Z /\ (Z.abs (planb3_g1_A 5) < 2 ^ 86)%Z.
Proof. split; vm_compute; reflexivity. (* GRADE: C *) Defined.

(* 4.4. 39/39 strict pair-denominator bounds on both B-side (17-bit) and A-side (18-bit). *)
Definition pd_fz_pair_denom_B_strict_at (n : nat) : bool :=
  Z.ltb (Z.abs (planb3_g1_B (S n)) + Z.abs (planb3_g1_B n)) (2 ^ Z.of_nat (17 * S n + 1))%Z.

Definition pd_fz_pair_denom_A_strict_at (n : nat) : bool :=
  Z.ltb (Z.abs (planb3_g1_A (S n)) + Z.abs (planb3_g1_A n)) (2 ^ Z.of_nat (18 * S n + 1))%Z.

Example pd_fz_pair_denom_B_strict_1_39_ok :
  pd_for_range 1 39 pd_fz_pair_denom_B_strict_at = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Defined.

Example pd_fz_pair_denom_A_strict_1_39_ok :
  pd_for_range 1 39 pd_fz_pair_denom_A_strict_at = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Defined.

(* 4.5. 40/40 nonzero integer rows and nonzero B-denominator batteries. *)
Definition pd_fz_row_nz_at (n : nat) : bool :=
  negb (andb (Z.eqb (planb3_g1_A n) 0) (Z.eqb (planb3_g1_B n) 0)).

Example pd_fz_row_nz_1_40_ok : pd_for_range 1 40 pd_fz_row_nz_at = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Defined.

Definition pd_fz_B_nz_at (n : nat) : bool := negb (Z.eqb (planb3_g1_B n) 0).

Example pd_fz_B_nz_1_40_ok : pd_for_range 1 40 pd_fz_B_nz_at = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Defined.

(* 4.6. Concrete determinant value, sign-change, and v2 spot pins (LOCK-3 anchors). *)
Example pd_fz_delta1_pin :
  pd_delta_fz 1 = 67488768%Z /\ pd_v2 (pd_delta_fz 1) = 10%nat.
Proof. split; vm_compute; reflexivity. (* GRADE: C *) Defined.

Example pd_fz_delta_sign_flip_9_10_pin :
  ((0 <? pd_delta_fz 9)%Z, (pd_delta_fz 10 <? 0)%Z, pd_v2 (pd_delta_fz 9), pd_v2 (pd_delta_fz 10))
  = (true, true, 33%nat, 30%nat).
Proof. vm_compute. reflexivity. (* GRADE: C *) Defined.

Example pd_fz_delta_tail_38_39_pin :
  ((pd_delta_fz 38 <? 0)%Z, (pd_delta_fz 39 <? 0)%Z, pd_v2 (pd_delta_fz 38), pd_v2 (pd_delta_fz 39))
  = (true, true, 90%nat, 92%nat).
Proof. vm_compute. reflexivity. (* GRADE: C *) Defined.

Definition pd_fz_spot_bundle_check : bool :=
  andb (Z.eqb (pd_delta_fz 1) 67488768)
  (andb (Nat.eqb (pd_v2 (pd_delta_fz 1)) 10)
  (andb (Z.ltb 0 (pd_delta_fz 9))
  (andb (Z.ltb (pd_delta_fz 10) 0)
  (andb (Nat.eqb (pd_v2 (pd_delta_fz 9)) 33)
  (andb (Nat.eqb (pd_v2 (pd_delta_fz 10)) 30)
  (andb (Z.ltb (pd_delta_fz 38) 0)
  (andb (Z.ltb (pd_delta_fz 39) 0)
  (andb (Nat.eqb (pd_v2 (pd_delta_fz 38)) 90)
        (Nat.eqb (pd_v2 (pd_delta_fz 39)) 92))))))))).

Example pd_fz_spot_bundle_ok : pd_fz_spot_bundle_check = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Defined.

(* 4.7. Reflected universal Set-carried theorems over the entire 39-row table. *)

Lemma pd_v2_pos_pow2_le : forall p : positive,
  (2 ^ Z.of_nat (pd_v2_pos p) <= Zpos p)%Z.
Proof.
  intro p. induction p as [p IH | p IH |].
  - simpl. lia.
  - cbn [pd_v2_pos].
    assert (Hs : Z.of_nat (S (pd_v2_pos p)) = Z.succ (Z.of_nat (pd_v2_pos p))) by lia.
    rewrite Hs, Z.pow_succ_r by (pose proof (Nat2Z.is_nonneg (pd_v2_pos p)); lia).
    pose proof (Pos2Z.inj_xO p) as HxO.
    rewrite HxO.
    set (v := (2 ^ Z.of_nat (pd_v2_pos p))%Z) in *.
    assert (H2 : (2 * v <= 2 * Zpos p)%Z).
    { apply Z.mul_le_mono_nonneg_l; [lia | exact IH]. }
    lia.
  - simpl. lia.
(* GRADE: M *) Defined.

Theorem pd_fz_nz_all_1_39 : forall n : nat,
  (1 <= n <= 39)%nat ->
  piu_mu_ZleT 1 (Z.abs (pd_delta_fz n)).
Proof.
  intros n Hn.
  pose proof (pd_for_range_correct 1 39 pd_fz_nz_at ltac:(lia) pd_fz_nz_1_39_ok n Hn) as Hok.
  unfold pd_fz_nz_at in Hok.
  apply negb_true_iff in Hok.
  apply Z.eqb_neq in Hok. apply piu_mu_ZleT_i. lia.
(* GRADE: M *) Defined.

Theorem pd_fz_v2_ge10_all_1_39 : forall n : nat,
  (1 <= n <= 39)%nat ->
  piu_mu_ZleT (2 ^ 10) (Z.abs (pd_delta_fz n)).
Proof.
  intros n Hn.
  pose proof (pd_for_range_correct 1 39 pd_fz_v2_ge10_at ltac:(lia) pd_fz_v2_ge10_1_39_ok n Hn) as Hok.
  unfold pd_fz_v2_ge10_at in Hok.
  apply Nat.leb_le in Hok.
  assert (Hv2le : forall z : Z, (z <> 0)%Z -> (2 ^ Z.of_nat (pd_v2 z) <= Z.abs z)%Z).
  { intros z Hne. unfold pd_v2.
    destruct z as [| p | p]; [contradiction | exact (pd_v2_pos_pow2_le p) | exact (pd_v2_pos_pow2_le p)]. }
  destruct (pd_fz_nz_all_1_39 n Hn) as [Hnz1].
  assert (Hne : (pd_delta_fz n <> 0)%Z) by lia.
  pose proof (Hv2le (pd_delta_fz n) Hne) as Hbase.
  apply piu_mu_ZleT_i.
  eapply Z.le_trans; [| exact Hbase].
  apply Z.pow_le_mono_r; [lia | lia].
(* GRADE: T *) Defined.

Theorem pd_fz_B_le_2p17_all_1_40 : forall n : nat,
  (1 <= n <= 40)%nat ->
  piu_mu_ZleT (Z.abs (planb3_g1_B n)) (2 ^ Z.of_nat (17 * n)).
Proof.
  intros n Hn.
  pose proof (pd_for_range_correct 1 40 pd_fz_B_le_2p17_at ltac:(lia) pd_fz_B_le_2p17_1_40_ok n Hn) as Hok.
  unfold pd_fz_B_le_2p17_at in Hok.
  apply Z.leb_le in Hok. apply piu_mu_ZleT_i. exact Hok.
(* GRADE: M *) Defined.

Theorem pd_fz_A_le_2p18_all_1_40 : forall n : nat,
  (1 <= n <= 40)%nat ->
  piu_mu_ZleT (Z.abs (planb3_g1_A n)) (2 ^ Z.of_nat (18 * n)).
Proof.
  intros n Hn.
  pose proof (pd_for_range_correct 1 40 pd_fz_A_le_2p18_at ltac:(lia) pd_fz_A_le_2p18_1_40_ok n Hn) as Hok.
  unfold pd_fz_A_le_2p18_at in Hok.
  apply Z.leb_le in Hok. apply piu_mu_ZleT_i. exact Hok.
(* GRADE: M *) Defined.

Theorem pd_fz_B_nz_all_1_40 : forall n : nat,
  (1 <= n <= 40)%nat ->
  piu_mu_ZleT 1 (Z.abs (planb3_g1_B n)).
Proof.
  intros n Hn.
  pose proof (pd_for_range_correct 1 40 pd_fz_B_nz_at ltac:(lia) pd_fz_B_nz_1_40_ok n Hn) as Hok.
  unfold pd_fz_B_nz_at in Hok.
  apply negb_true_iff in Hok.
  apply Z.eqb_neq in Hok. apply piu_mu_ZleT_i. lia.
(* GRADE: M *) Defined.

Theorem pd_fz_row_lock_2_39 : forall n : nat,
  (2 <= n <= 39)%nat ->
  S01_BaseRing.Id (andb (Z.eqb (planb3_g1_A n) 0) (Z.eqb (planb3_g1_B n) 0)) false.
Proof.
  intros n Hn.
  destruct n as [| m]; [lia |].
  apply (pd_row_lock_pair planb3_g1_A planb3_g1_B m).
  - apply pd_eq_to_id.
    pose proof (pd_for_range_correct 1 39 pd_fz_nz_at ltac:(lia) pd_fz_nz_1_39_ok m ltac:(lia)) as H1.
    unfold pd_fz_nz_at in H1. apply negb_true_iff in H1. exact H1.
  - apply pd_eq_to_id.
    pose proof (pd_for_range_correct 1 39 pd_fz_nz_at ltac:(lia) pd_fz_nz_1_39_ok (S m) ltac:(lia)) as H2.
    unfold pd_fz_nz_at in H2. apply negb_true_iff in H2. exact H2.
(* GRADE: M *) Defined.

(* Universal 39-row T-LOCK8-B3 bundle on the frozen calibration table. *)
Theorem pd_fz_t_lock8_b3_all_1_39 : forall (sigma tau : nat) (x : Q) (n : nat),
  (1 <= n <= 39)%nat ->
  piu_mu_and3
    (piu_mu_QleT
       ((1 # 1) / inject_Z (Z.abs (planb3_g1_B (S n)) + Z.abs (planb3_g1_B n)))
       (pd_maxQ (Qabs (pd_lin_val planb3_g1_A planb3_g1_B x n))
                (Qabs (pd_lin_val planb3_g1_A planb3_g1_B x (S n)))))
    (piu_mu_QleT
       (pd_pow2Q_neg (17 * S n + 1))
       (pd_maxQ (Qabs (pd_lin_val planb3_g1_A planb3_g1_B x n))
                (Qabs (pd_lin_val planb3_g1_A planb3_g1_B x (S n)))))
    (piu_mu_QleT
       (pd_pow2Q_pos 10 / pd_pow2Q_pos (17 * S n + 1))
       (pd_maxQ (Qabs (pd_lin_val planb3_g1_A planb3_g1_B x n))
                (Qabs (pd_lin_val planb3_g1_A planb3_g1_B x (S n))))).
Proof.
  intros sigma tau x n Hn.
  assert (Hn1 : (1 <= n)%nat) by lia.
  assert (HnS : (1 <= S n <= 40)%nat) by lia.
  pose proof (pd_fz_nz_all_1_39 n Hn) as Hnz.
  pose proof (pd_fz_v2_ge10_all_1_39 n Hn) as Hv2.
  pose proof (pd_fz_B_le_2p17_all_1_40 n ltac:(lia)) as HBn.
  pose proof (pd_fz_B_le_2p17_all_1_40 (S n) HnS) as HBsn.
  exact (piu_mu_and3_i _ _ _
    (pd_pair_lb_B_exact planb3_g1_A planb3_g1_B x n Hnz)
    (pd_t_lock8_b3_pair_cap planb3_g1_A planb3_g1_B 17 x n Hnz HBn HBsn)
    (pd_t_lock8_b3_v2_sharp_div planb3_g1_A planb3_g1_B 17 10 x n Hv2 HBn HBsn)).
(* GRADE: T *) Defined.

(* Universal 39-row quotient pair-delta cap on the frozen table. *)
Theorem pd_fz_quot_pair_cap_all_1_39 : forall (x : Q) (n : nat),
  (1 <= n <= 39)%nat ->
  piu_mu_QleT
    (pd_pow2Q_neg (17 * (2 * n + 1) + 1))
    (pd_maxQ (Qabs (x + inject_Z (planb3_g1_A n) / inject_Z (planb3_g1_B n)))
             (Qabs (x + inject_Z (planb3_g1_A (S n)) / inject_Z (planb3_g1_B (S n))))).
Proof.
  intros x n Hn.
  pose proof (pd_fz_nz_all_1_39 n Hn) as Hnz.
  pose proof (pd_fz_B_nz_all_1_40 n ltac:(lia)) as Hbn1.
  pose proof (pd_fz_B_nz_all_1_40 (S n) ltac:(lia)) as Hbsn1.
  pose proof (pd_fz_B_le_2p17_all_1_40 n ltac:(lia)) as HBn.
  pose proof (pd_fz_B_le_2p17_all_1_40 (S n) ltac:(lia)) as HBsn.
  exact (pd_quot_pair_cap_pow2 planb3_g1_A planb3_g1_B 17 x n Hnz Hbn1 Hbsn1 HBn HBsn).
(* GRADE: T *) Defined.

(* Universal 39-row pointwise tau-ceiling bundle on the frozen table. *)
Theorem pd_fz_tau_cap_all_1_39 : forall (tau : nat) (x : Q) (n : nat),
  (1 <= n <= 39)%nat ->
  piu_mu_QleT (Qabs (pd_lin_val planb3_g1_A planb3_g1_B x n) * piu_mu_epos (tau * n)) (1 # 1) ->
  piu_mu_QleT (Qabs (pd_lin_val planb3_g1_A planb3_g1_B x (S n)) * piu_mu_epos (tau * S n)) (1 # 1) ->
  piu_mu_and2
    (piu_mu_ZleT (Z.of_nat (tau * n)) (Z.of_nat (17 * S n + 1)))
    (piu_mu_ZleT (Z.of_nat (tau * n + 10)) (Z.of_nat (17 * S n + 1))).
Proof.
  intros tau x n Hn Hv1 Hv2.
  assert (HnS : (1 <= S n <= 40)%nat) by lia.
  pose proof (pd_fz_nz_all_1_39 n Hn) as Hnz.
  pose proof (pd_fz_v2_ge10_all_1_39 n Hn) as Hv2_10.
  pose proof (pd_fz_B_le_2p17_all_1_40 n ltac:(lia)) as HBn.
  pose proof (pd_fz_B_le_2p17_all_1_40 (S n) HnS) as HBsn.
  constructor.
  - exact (pd_tau_pointwise_cap planb3_g1_A planb3_g1_B 17 tau x n Hnz HBn HBsn Hv1 Hv2).
  - exact (pd_tau_pointwise_cap_v2 planb3_g1_A planb3_g1_B 17 tau 10 x n Hv2_10 HBn HBsn Hv1 Hv2).
(* GRADE: T *) Defined.

(* 4.8. Total ab_def carrier (planb4_g1_A/B, planb4_sl4_delta) transport for
   n = 1..5 using planb4_ab_Acal_1..6 / Bcal_1..6 (zero Laurent evaluation). *)

Lemma pd_ab_A_eq_fz_1_6 : forall k : nat,
  (1 <= k <= 6)%nat -> (planb4_g1_A k = planb3_g1_A k)%Z.
Proof.
  intros k Hk.
  destruct k as [| [| [| [| [| [| [| k']]]]]]]; try lia.
  - exact (proj1 (Z.eqb_eq _ _) planb4_ab_Acal_1).
  - exact (proj1 (Z.eqb_eq _ _) planb4_ab_Acal_2).
  - exact (proj1 (Z.eqb_eq _ _) planb4_ab_Acal_3).
  - exact (proj1 (Z.eqb_eq _ _) planb4_ab_Acal_4).
  - exact (proj1 (Z.eqb_eq _ _) planb4_ab_Acal_5).
  - exact (proj1 (Z.eqb_eq _ _) planb4_ab_Acal_6).
(* GRADE: M *) Defined.

Lemma pd_ab_B_eq_fz_1_6 : forall k : nat,
  (1 <= k <= 6)%nat -> (planb4_g1_B k = planb3_g1_B k)%Z.
Proof.
  intros k Hk.
  destruct k as [| [| [| [| [| [| [| k']]]]]]]; try lia.
  - exact (proj1 (Z.eqb_eq _ _) planb4_ab_Bcal_1).
  - exact (proj1 (Z.eqb_eq _ _) planb4_ab_Bcal_2).
  - exact (proj1 (Z.eqb_eq _ _) planb4_ab_Bcal_3).
  - exact (proj1 (Z.eqb_eq _ _) planb4_ab_Bcal_4).
  - exact (proj1 (Z.eqb_eq _ _) planb4_ab_Bcal_5).
  - exact (proj1 (Z.eqb_eq _ _) planb4_ab_Bcal_6).
(* GRADE: M *) Defined.

Theorem pd_ab_delta_eq_fz_1_5 : forall n : nat,
  (1 <= n <= 5)%nat ->
  S01_BaseRing.Id (planb4_sl4_delta n) (pd_delta_fz n).
Proof.
  intros n Hn.
  unfold planb4_sl4_delta, pd_delta_fz, pd_det.
  apply pd_eq_to_id.
  rewrite (pd_ab_A_eq_fz_1_6 n ltac:(lia)),
          (pd_ab_B_eq_fz_1_6 (S n) ltac:(lia)),
          (pd_ab_A_eq_fz_1_6 (S n) ltac:(lia)),
          (pd_ab_B_eq_fz_1_6 n ltac:(lia)).
  reflexivity.
(* GRADE: M *) Defined.

Theorem pd_ab_delta_nz_1_5 : forall n : nat,
  (1 <= n <= 5)%nat ->
  S01_BaseRing.Id (Z.eqb (planb4_sl4_delta n) 0) false.
Proof.
  intros n Hn.
  apply pd_eq_to_id.
  unfold planb4_sl4_delta, pd_delta_fz, pd_det.
  rewrite (pd_ab_A_eq_fz_1_6 n ltac:(lia)),
          (pd_ab_B_eq_fz_1_6 (S n) ltac:(lia)),
          (pd_ab_A_eq_fz_1_6 (S n) ltac:(lia)),
          (pd_ab_B_eq_fz_1_6 n ltac:(lia)).
  pose proof (pd_for_range_correct 1 39 pd_fz_nz_at ltac:(lia) pd_fz_nz_1_39_ok n ltac:(lia)) as Hok.
  unfold pd_fz_nz_at in Hok. apply negb_true_iff in Hok. exact Hok.
(* GRADE: M *) Defined.

(* Total ab_def carrier B3 certificate on n = 1..5 (zero delta hypothesis!). *)
Theorem pd_ab_t_lock8_b3_1_5 : forall (x : Q) (n : nat),
  (1 <= n <= 5)%nat ->
  piu_mu_and2
    (piu_mu_QleT
       ((1 # 1) / inject_Z (Z.abs (planb4_g1_B (S n)) + Z.abs (planb4_g1_B n)))
       (pd_maxQ (Qabs (pd_lin_val planb4_g1_A planb4_g1_B x n))
                (Qabs (pd_lin_val planb4_g1_A planb4_g1_B x (S n)))))
    (piu_mu_QleT
       (pd_pow2Q_neg (17 * S n + 1))
       (pd_maxQ (Qabs (pd_lin_val planb4_g1_A planb4_g1_B x n))
                (Qabs (pd_lin_val planb4_g1_A planb4_g1_B x (S n))))).
Proof.
  intros x n Hn.
  assert (HB1 : (planb4_g1_B n = planb3_g1_B n)%Z) by (apply pd_ab_B_eq_fz_1_6; lia).
  assert (HB2 : (planb4_g1_B (S n) = planb3_g1_B (S n))%Z) by (apply pd_ab_B_eq_fz_1_6; lia).
  assert (Hnz : piu_mu_ZleT 1 (Z.abs (pd_det planb4_g1_A planb4_g1_B n))).
  { destruct (pd_nz_ge_1 _ (pd_ab_delta_nz_1_5 n Hn)) as [Hz].
    unfold planb4_sl4_delta in Hz. apply piu_mu_ZleT_i. exact Hz. }
  assert (HBn : piu_mu_ZleT (Z.abs (planb4_g1_B n)) (2 ^ Z.of_nat (17 * n))).
  { apply piu_mu_ZleT_i. rewrite HB1.
    destruct (pd_fz_B_le_2p17_all_1_40 n ltac:(lia)) as [H]. exact H. }
  assert (HBsn : piu_mu_ZleT (Z.abs (planb4_g1_B (S n))) (2 ^ Z.of_nat (17 * S n))).
  { apply piu_mu_ZleT_i. rewrite HB2.
    destruct (pd_fz_B_le_2p17_all_1_40 (S n) ltac:(lia)) as [H]. exact H. }
  exact (piu_mu_and2_i _ _
    (pd_pair_lb_B_exact planb4_g1_A planb4_g1_B x n Hnz)
    (pd_t_lock8_b3_pair_cap planb4_g1_A planb4_g1_B 17 x n Hnz HBn HBsn)).
(* GRADE: T *) Defined.

(* 4.9. Concrete rational x0 = 314159265/10^8 vm_compute witness battery on
   planb3_g1_A/B for n = 1..5 (matching total ab_def carrier planb4_g1_A/B on
   n = 1..6 via pd_ab_A_eq_fz_1_6 / pd_ab_B_eq_fz_1_6; linear-form and quotient caps). *)
Definition pd_x0 : Q := (314159265 # 100000000).

Definition pd_ab_x0_pair_check_at (n : nat) : bool :=
  let l1 := Qabs (pd_lin_val planb3_g1_A planb3_g1_B pd_x0 n) in
  let l2 := Qabs (pd_lin_val planb3_g1_A planb3_g1_B pd_x0 (S n)) in
  let mx := pd_maxQ l1 l2 in
  let lbB := (1 # 1) / inject_Z (Z.abs (planb3_g1_B (S n)) + Z.abs (planb3_g1_B n)) in
  let cap17 := pd_pow2Q_neg (17 * S n + 1) in
  let q1 := Qabs (pd_x0 + inject_Z (planb3_g1_A n) / inject_Z (planb3_g1_B n)) in
  let q2 := Qabs (pd_x0 + inject_Z (planb3_g1_A (S n)) / inject_Z (planb3_g1_B (S n))) in
  let mxq := pd_maxQ q1 q2 in
  let qcap17 := pd_pow2Q_neg (17 * (2 * n + 1) + 1) in
  andb (Qle_bool lbB mx)
  (andb (Qle_bool cap17 lbB)
  (andb (Qle_bool cap17 mx)
        (Qle_bool qcap17 mxq))).

Example pd_ab_x0_pair_1_5_ok : pd_for_range 1 5 pd_ab_x0_pair_check_at = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Defined.

Example pd_ab_x0_quot_det_1_5_ok :
  pd_for_range 1 5 (fun n =>
    Qeq_bool (inject_Z (planb3_g1_A n) / inject_Z (planb3_g1_B n)
              - inject_Z (planb3_g1_A (S n)) / inject_Z (planb3_g1_B (S n)))
             (inject_Z (pd_delta_fz n) / (inject_Z (planb3_g1_B n) * inject_Z (planb3_g1_B (S n)))))
  = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Defined.

Example pd_ab_delta_eq_fz_1_5_bool_ok :
  pd_for_range 1 5 (fun n => Z.eqb (planb4_sl4_delta n) (pd_delta_fz n)) = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Defined.

Example pd_ab_row_lock_1_5_bool_ok :
  pd_for_range 1 5 (fun n =>
    negb (andb (Z.eqb (planb4_g1_A n) 0) (Z.eqb (planb4_g1_B n) 0))) = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Defined.

Definition pd_ab_x0_quot_bound_check_at (n : nat) : bool :=
  let lb := pd_pow2Q_neg (17 * (2 * n + 1) + 1) in
  let e1 := Qabs (pd_x0 + inject_Z (planb3_g1_A n) / inject_Z (planb3_g1_B n)) in
  let e2 := Qabs (pd_x0 + inject_Z (planb3_g1_A (S n)) / inject_Z (planb3_g1_B (S n))) in
  Qle_bool lb (pd_maxQ e1 e2).

Example pd_ab_x0_quot_bound_1_5_ok :
  pd_for_range 1 5 pd_ab_x0_quot_bound_check_at = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Defined.

Example pd_pow2_scale_spot_ok :
  Qeq_bool (pd_pow2Q_pos 35 * pd_pow2Q_neg 35) (1 # 1) = true /\
  Qeq_bool (pd_pow2Q_pos 17) (piu_mu_epos 17) = true /\
  Qeq_bool (pd_pow2Q_neg 35) ((1 # 1) / ((2 # 1) * piu_mu_epos 17 * piu_mu_epos 17)) = true.
Proof. repeat split; vm_compute; reflexivity. (* GRADE: C *) Defined.

Example pd_bernoulli_spot_ok :
  let r := (167553 # 10000) in
  let s := (274533 # 10000) in
  let eps := (s - r) / r in
  Qle_bool ((1 # 1) + (10 # 1) * eps) (Qpower ((1 # 1) + eps) 10%Z) = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Defined.

Example pd_v2_sharp_spot_1_ok :
  let lb1 := pd_pow2Q_pos 10 / pd_pow2Q_pos (17 * 2 + 1) in
  let lb2 := pd_pow2Q_neg (17 * 2 + 1) in
  pd_Qlt_bool lb2 lb1 = true /\ Qeq_bool lb1 (pd_pow2Q_neg (17 * 2 + 1 - 10)) = true.
Proof. split; vm_compute; reflexivity. (* GRADE: C *) Defined.

Example pd_tau_ceiling_witness_spot_ok :
  (17 * (17 + 2) + 1 <? 18 * (17 + 2))%Z = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Defined.

(* ========================================================================= *)
(* Section 5. E-a Honesty Anchor (UNINHABITED open gap) and Three            *)
(*            Designed-Red Negative Controls.                                *)
(* ========================================================================= *)

(* UNINHABITED E-a honesty anchor: registers the genuinely open upstream
   LOCK-GAP-2 target (escape-row growth bound at sigma_eff = 11.5948608805
   on the total planb4_g1_A/B carrier paired with universal delta <> 0).
   No inhabitant is minted anywhere in this file; B3 proves only the
   integrality ceiling and demonstrates pure integrality has zero binding
   force on tau (headroom ratio ~0.1638). *)
Definition pd_lock_b2_sigeff_open_face (p : Z) (q : nat) (Hq : (1 <= q)%nat)
  (M_sig : nat -> Z) : Set :=
  sigT (fun n : nat =>
    prod (piu_mu_ZleT 1 (Z.abs (planb4_sl4_delta n)))
         (piu_mu_and3
           (piu_mu_ZleT (Z.abs (planb4_g1_A n)) (M_sig n))
           (piu_mu_ZleT (Z.abs (planb4_g1_B n)) (M_sig n))
           (piu_mu_ZleT 1 (Z.abs (planb4_g1_A n * Z.of_nat q + planb4_g1_B n * p))))).

(* Three designed-red negative controls (all expected false):
   nc1: wrong headroom claim tau/sigma >= 1/5 (actual ~0.163848 < 1/6 < 1/5);
   nc2: wrong B3 ceiling reversal claiming 2^(-307) <= 2^(-324) at sigma=17, tau=18, n=18;
   nc3: wrong universal Hcoef@17 A-side claim |A_fz 5| <= 2^85 (refuted by n=5 tension). *)

Definition pd_nc1 : bool := Qle_bool (1 # 5) pd_headroom_ratio.

Definition pd_nc2 : bool :=
  Qle_bool (pd_pow2Q_neg (17 * 18 + 1)) (pd_pow2Q_neg (18 * 18)).

Definition pd_nc3 : bool :=
  Z.leb (Z.abs (planb3_g1_A 5)) (2 ^ Z.of_nat (17 * 5)).

Example pd_nc1_red : pd_nc1 = false.
Proof. vm_compute. reflexivity. (* GRADE: C *) Defined.

Example pd_nc2_red : pd_nc2 = false.
Proof. vm_compute. reflexivity. (* GRADE: C *) Defined.

Example pd_nc3_red : pd_nc3 = false.
Proof. vm_compute. reflexivity. (* GRADE: C *) Defined.

Definition pd_neg_battery : bool :=
  andb (negb pd_nc1) (andb (negb pd_nc2) (negb pd_nc3)).

Example pd_neg_battery_ok : pd_neg_battery = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Defined.

(* ========================================================================= *)
(* Section 6. Complete Print Assumptions audit (Closed under global context).*)
(* ========================================================================= *)

Print Assumptions pd_pow2_nat.
Print Assumptions pd_pow2Q_pos.
Print Assumptions pd_pow2Q_neg.
Print Assumptions pd_pow2_nat_Z.
Print Assumptions pd_pow2_nat_add.
Print Assumptions pd_pow2_nat_S.
Print Assumptions pd_pow2_nat_inj.
Print Assumptions pd_nat_lt_dec.
Print Assumptions pd_Z_lt_dec.
Print Assumptions pd_pow2Q_pos_eq_epos.
Print Assumptions pd_pow2Q_pos_gt0.
Print Assumptions pd_pow2Q_neg_gt0.
Print Assumptions pd_pow2Q_pos_add.
Print Assumptions pd_pow2Q_neg_add.
Print Assumptions pd_pow2Q_pos_mul_neg.
Print Assumptions pd_pow2Q_pos_S.
Print Assumptions pd_pow2Q_neg_S.
Print Assumptions pd_pow2_nat_le_Z.
Print Assumptions pd_pow2_nat_lt_Z.
Print Assumptions pd_pow2Q_pos_le_mono.
Print Assumptions pd_pow2Q_neg_le_mono.
Print Assumptions pd_pow2Q_neg_lt_mono.
Print Assumptions pd_maxQ.
Print Assumptions pd_minQ.
Print Assumptions pd_Qle_bool_false.
Print Assumptions pd_Qlt_bool.
Print Assumptions pd_Qlt_bool_true.
Print Assumptions pd_maxQ_ge_l.
Print Assumptions pd_maxQ_ge_r.
Print Assumptions pd_maxQ_ub.
Print Assumptions pd_maxQ_lt_ub.
Print Assumptions pd_maxQ_nonneg.
Print Assumptions pd_minQ_pos.
Print Assumptions pd_Qmult_le_compat_l.
Print Assumptions pd_Qmult_lt_compat_l.
Print Assumptions pd_Qmult_le_both.
Print Assumptions pd_Qmult_inv_l.
Print Assumptions pd_Qmult_le_inv_pos.
Print Assumptions pd_Qmul_div_cancel.
Print Assumptions pd_Qmul_div_cancel_l.
Print Assumptions pd_Qpower_S.
Print Assumptions pd_Qpower_wd.
Print Assumptions pd_det.
Print Assumptions pd_lin_val.
Print Assumptions pd_lin_dval.
Print Assumptions pd_qerr.
Print Assumptions pd_hom_dval.
Print Assumptions pd_det_eq_sl4.
Print Assumptions pd_eq_to_id.
Print Assumptions pd_nz_ge_1.
Print Assumptions pd_sl4_nz_ge_1.
Print Assumptions pd_Qabs_inject_Z.
Print Assumptions pd_inject_Z_nonneg.
Print Assumptions pd_inject_Z_pos.
Print Assumptions pd_inject_Z_plus_pos.
Print Assumptions pd_Qabs_sub_le.
Print Assumptions pd_Qabs_pos_id.
Print Assumptions pd_Qle_of_eq.
Print Assumptions pd_Qle_eq_l.
Print Assumptions pd_Qle_eq_r.
Print Assumptions pd_Qlt_of_eq_l.
Print Assumptions pd_Qlt_of_eq_r.
Print Assumptions pd_Qle_compat.
Print Assumptions pd_Qabs_wd.
Print Assumptions pd_Qmult_wd.
Print Assumptions pd_Qdiv_wd.
Print Assumptions pd_Qabs_div.
Print Assumptions pd_row_lock_single.
Print Assumptions pd_row_lock_pair.
Print Assumptions pd_lin_dval_satisfies_Htri.
Print Assumptions pd_hom_dval_satisfies_Htri.
Print Assumptions pd_lin_val_rat_eq.
Print Assumptions pd_elim_B_Z.
Print Assumptions pd_elim_A_Z.
Print Assumptions pd_inject_Z_det.
Print Assumptions pd_elim_B_Q.
Print Assumptions pd_elim_A_Q.
Print Assumptions pd_elim_B_abs_Q.
Print Assumptions pd_elim_A_abs_Q.
Print Assumptions pd_pair_lb_from_elim.
Print Assumptions pd_det_nz_B_sum_pos.
Print Assumptions pd_pair_lb_B_exact.
Print Assumptions pd_pair_lb_A_exact.
Print Assumptions pd_pair_lb_min_exact.
Print Assumptions pd_t_lock8_b3_pair_cap.
Print Assumptions pd_t_lock8_b3_pair_cap_dval.
Print Assumptions pd_t_lock8_b3_of_sl4_nz.
Print Assumptions pd_t_lock8_b3_cap_contra.
Print Assumptions pd_t_lock8_b3_v2_sharp.
Print Assumptions pd_t_lock8_b3_v2_sharp_div.
Print Assumptions pd_pow2Q_inv_pos_eq_neg.
Print Assumptions pd_mul_pow2_le_1_inv.
Print Assumptions pd_mul_epos_le_1_neg.
Print Assumptions pd_tau_pointwise_cap.
Print Assumptions pd_tau_pointwise_cap_v2.
Print Assumptions pd_tau_le_sigma_ceiling.
Print Assumptions pd_bernoulli_Q.
Print Assumptions pd_Zpow2_ge_1.
Print Assumptions pd_Zpow2_lt_of_lt.
Print Assumptions pd_Qpower_inv.
Print Assumptions pd_tau_le_sigma_ceiling_Q.
Print Assumptions pd_quot_det_eq.
Print Assumptions pd_quot_pair_lb_B.
Print Assumptions pd_quot_pair_cap_pow2.
Print Assumptions pd_sigma_bit.
Print Assumptions pd_tau_bit.
Print Assumptions pd_headroom_ratio.
Print Assumptions pd_headroom_slack.
Print Assumptions pd_headroom_slack_bit.
Print Assumptions pd_sigma_eff_lock8.
Print Assumptions pd_sigma_eff_bit.
Print Assumptions pd_headroom_ratio_eff.
Print Assumptions pd_delta_sigma_lock8.
Print Assumptions pd_headroom_base_invariant.
Print Assumptions pd_sigma_bracket_12.
Print Assumptions pd_tau_bracket_12.
Print Assumptions pd_headroom_bracket_12.
Print Assumptions pd_headroom_bracket_4.
Print Assumptions pd_b3_deadend_verdict.
Print Assumptions pd_sigma_bit_bracket_12.
Print Assumptions pd_tau_bit_bracket_12.
Print Assumptions pd_headroom_slack_bracket_12.
Print Assumptions pd_headroom_slack_bit_bracket_12.
Print Assumptions pd_ratio_eff_bracket_12.
Print Assumptions pd_delta_sig_eff_bracket_12.
Print Assumptions pd_mu223_bracket_12.
Print Assumptions pd_sigma_eff_bit_bracket_12.
Print Assumptions pd_headroom_bundle_check.
Print Assumptions pd_headroom_bundle_ok.
Print Assumptions pd_delta_fz.
Print Assumptions pd_in_range.
Print Assumptions pd_for_range.
Print Assumptions pd_for_range_correct.
Print Assumptions pd_fz_nz_at.
Print Assumptions pd_fz_nz_1_39_ok.
Print Assumptions pd_v2_pos.
Print Assumptions pd_v2.
Print Assumptions pd_v2_pos_eq_zz.
Print Assumptions pd_fz_v2_ge10_at.
Print Assumptions pd_fz_v2_ge10_1_39_ok.
Print Assumptions pd_zz_v2_neg_pin.
Print Assumptions pd_fz_B_le_2p17_at.
Print Assumptions pd_fz_A_le_2p18_at.
Print Assumptions pd_fz_A_le_2p17_ne5_at.
Print Assumptions pd_fz_B_le_2p17_1_40_ok.
Print Assumptions pd_fz_A_le_2p18_1_40_ok.
Print Assumptions pd_fz_A_le_2p17_except5_ok.
Print Assumptions pd_fz_A5_tension_pin.
Print Assumptions pd_fz_pair_denom_B_strict_at.
Print Assumptions pd_fz_pair_denom_A_strict_at.
Print Assumptions pd_fz_pair_denom_B_strict_1_39_ok.
Print Assumptions pd_fz_pair_denom_A_strict_1_39_ok.
Print Assumptions pd_fz_row_nz_at.
Print Assumptions pd_fz_row_nz_1_40_ok.
Print Assumptions pd_fz_B_nz_at.
Print Assumptions pd_fz_B_nz_1_40_ok.
Print Assumptions pd_fz_delta1_pin.
Print Assumptions pd_fz_delta_sign_flip_9_10_pin.
Print Assumptions pd_fz_delta_tail_38_39_pin.
Print Assumptions pd_fz_spot_bundle_check.
Print Assumptions pd_fz_spot_bundle_ok.
Print Assumptions pd_v2_pos_pow2_le.
Print Assumptions pd_fz_nz_all_1_39.
Print Assumptions pd_fz_v2_ge10_all_1_39.
Print Assumptions pd_fz_B_le_2p17_all_1_40.
Print Assumptions pd_fz_A_le_2p18_all_1_40.
Print Assumptions pd_fz_row_lock_2_39.
Print Assumptions pd_fz_t_lock8_b3_all_1_39.
Print Assumptions pd_fz_B_nz_all_1_40.
Print Assumptions pd_fz_quot_pair_cap_all_1_39.
Print Assumptions pd_fz_tau_cap_all_1_39.
Print Assumptions pd_ab_A_eq_fz_1_6.
Print Assumptions pd_ab_B_eq_fz_1_6.
Print Assumptions pd_ab_delta_eq_fz_1_5.
Print Assumptions pd_ab_delta_nz_1_5.
Print Assumptions pd_ab_t_lock8_b3_1_5.
Print Assumptions pd_x0.
Print Assumptions pd_ab_x0_pair_check_at.
Print Assumptions pd_ab_x0_pair_1_5_ok.
Print Assumptions pd_ab_x0_quot_det_1_5_ok.
Print Assumptions pd_ab_delta_eq_fz_1_5_bool_ok.
Print Assumptions pd_ab_row_lock_1_5_bool_ok.
Print Assumptions pd_ab_x0_quot_bound_check_at.
Print Assumptions pd_ab_x0_quot_bound_1_5_ok.
Print Assumptions pd_pow2_scale_spot_ok.
Print Assumptions pd_bernoulli_spot_ok.
Print Assumptions pd_v2_sharp_spot_1_ok.
Print Assumptions pd_tau_ceiling_witness_spot_ok.
Print Assumptions pd_lock_b2_sigeff_open_face.
Print Assumptions pd_nc1.
Print Assumptions pd_nc2.
Print Assumptions pd_nc3.
Print Assumptions pd_nc1_red.
Print Assumptions pd_nc2_red.
Print Assumptions pd_nc3_red.
Print Assumptions pd_neg_battery.
Print Assumptions pd_neg_battery_ok.
