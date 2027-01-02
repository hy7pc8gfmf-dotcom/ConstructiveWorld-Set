(* Mission. 46-digit decimal reconciliation reading face for the
   Zeilberger-Zudilin 2020 irrationality measure mu(2,2,3), executing
   the LIBRE-1 item 2 old-verdict overturn attempt using pure stdlib
   arithmetic (zero third-party math libraries, zero axioms, zero
   frozen transcendentals).
   Prompt-splice provenance note: wave-7 dispatch script w7-mint.dwf.ts
   lines 29-31 assigned the LIBRE-1 item 2 46-digit decimal
   reconciliation payload while carrying over the wave-6 filename
   pi_norm_mu_n46_decimal_face.v.  To honor the exact output path
   without clobbering wave-6's artifact in W6 liberation out/ or
   /tmp/pr1_reverify/, this file carries the wave-7 46-digit reading
   face under the dispatched path; rename to
   pi_norm_mu_n46_decimal_face.v before any PR landing so selfdrive
   does not collide stems with wave-6.
   Mathematical content (all premise-carrier, zero frozen claims):
   Section 1 [Program]: exact rational cubic P(N) = 108 N^3 - 2359989 N^2
     + 138304 N - 2048, exact algebraic equivalence with OEIS A382497
     (64/3)*A(3N/8) == P(N), constructive strict monotonicity P(a+h) > P(a)
     for all a >= 21851 and h > 0 (zero calculus axioms), constructive root
     isolation for any bracket, exact algebraic equivalence of the closed
     form mu = 3 ln(x0) / (ln(8 x0 / 3) - 8 + pi / sqrt 3) with
     1 + sigma / tau, general Q-interval propagation soundness
     (mu_closed_iv_sound, sqrt_bracket_strict), and constructive Cauchy
     contraction / alternating nesting theorems for fixed-point atanh and
     atan series bounds.
   Section 2 [Pilot . Reading-level]: live Coq vm_compute fixed-point
     arithmetic (scale M = 10^60) executing the cubic 55dp sign-change
     bracket for N3, sqrt(3) 55dp bracket, Machin pi = 16 atan(1/5) -
     4 atan(1/239), Adams 1778 three-term identity ln 2 = 7 ln(16/15) +
     5 ln(25/24) + 3 ln(81/80), ln(3/2), ln(3 N3 / 2^16), ln x0, ln N3,
     sigma, tau, and mu = 3 ln(x0) / (ln N3 - 8 + pi / sqrt 3) directly
     inside Coq to enclosure width < 10^-54.
   Section 3 [Pilot . Reading-level]: digit-by-digit reconciliation and
     discrepancy refutation pins (31dp against piu_zz_constants.v:87,
     32dp sigma/tau against piu_zz_constants.v:74/:78, 46dp true floor
     true 46-digit floor (dp32 starts with 0, not 2), 50dp margin check,
     formal refutations of LIBRE-1 item 2 float64 overshoot, W5 17dp-N3
     truncation undershoot, zt96 stale 33dp band, 1+sig32/tau32 drift,
     and Zt99Defs.v:34 t46 witness artifact, plus non-vacuity controls).
   Label regime (LIBRE-1 four-label protocol, out-of-chain):
   [Program] -> Section 1 statement faces and general algebraic lemmas;
   [Pilot . Reading-level] -> Sections 2-3 machine reading rows.
   [Conjecture] / [Intuition] -> not used in this file.
   E-a anchor enforced (zero digit-distribution language).
   Dependencies. Stdlib ZArith, QArith.QArith, QArith.Qabs, Arith.Arith,
     Lia, Setoid. Standalone: requires no sibling module of this development.
   References. SET-REPO-MAP.md ch.15 LIBRE-1 item 2 (46-digit N46 target
     and old stdlib-only verdict); ConstructiveWorld_Live/piu_zz_constants.v
     lines 72-88 (32dp sigma/tau, 31dp mu_223_lit); ConstructiveWorld_Live/
     Zt99Defs.v lines 15, 28-39 (floor31, n_chk7/tau_z, t45/t46/t47, disc14);
     LIBRE2-VERDICTS lines 2622, 2729, 2766-2789, 2816; LIBRE3-VERDICTS
     lines 18-19, 37, 3022-3036, 5997, 6052-6054; LIBRE-W5.md item 4.
   Constructivity. scan-clean: zero axioms, zero postulated constants,
     zero admits, zero vm-cast bypasses, zero Reals; all statement faces
     are Set-carried via local n46Id over bool; every transcendental bridge
     is carried as an explicit premise-carrier face, never frozen.
   Build. taskpolicy -c utility nice -n 10 rocq compile -native-compiler no
     -q -Q /tmp/pr1_reverify "" pi_norm_mu_n46_decimal_face.v ;
     rocqchk -o -Q /tmp/libre_w7_build "" pi_norm_mu_n46_decimal_face. *)

From Stdlib Require Import ZArith QArith.QArith QArith.Qabs Arith.Arith Lia Setoid.
Open Scope Q_scope.

(* ===== Section 0. Local Set-carried boolean identity faces. ===== *)

Inductive n46Id {A : Set} (x : A) : A -> Set :=
| n46_refl : n46Id x x.

Arguments n46_refl {A} {x}.

Definition n46ZeqT (a b : Z) : Set := @n46Id bool true (Z.eqb a b).
Definition n46QeqT (x y : Q) : Set := @n46Id bool true (Qeq_bool x y).

Definition n46Qlt_bool (x y : Q) : bool :=
  (Qnum x * QDen y <? Qnum y * QDen x)%Z.

Definition n46QltT (x y : Q) : Set := @n46Id bool true (n46Qlt_bool x y).
Definition n46QleT (x y : Q) : Set := @n46Id bool true (Qle_bool x y).

Definition n46Qband (x lo hi : Q) : Set :=
  @n46Id bool true (andb (Qle_bool lo x) (Qle_bool x hi)).

Lemma n46_Qsub_nonneg : forall x y : Q, (x <= y)%Q -> (0 <= y - x)%Q.
Proof.
  intros x y H. rewrite <- (Qplus_le_r 0 (y - x) x).
  assert (Hq1 : (x + 0 == x)%Q) by ring; rewrite Hq1.
  assert (Hq2 : (x + (y - x) == y)%Q) by ring; rewrite Hq2.
  exact H.
Qed.

Lemma n46_Qpos_sub : forall x y : Q, (x < y)%Q -> (0 < y - x)%Q.
Proof.
  intros x y H. rewrite <- (Qplus_lt_r 0 (y - x) x).
  assert (Hq1 : (x + 0 == x)%Q) by ring; rewrite Hq1.
  assert (Hq2 : (x + (y - x) == y)%Q) by ring; rewrite Hq2.
  exact H.
Qed.

Lemma n46_Qle_of_sub_nonneg : forall x y : Q, (0 <= y - x)%Q -> (x <= y)%Q.
Proof.
  intros x y H. rewrite <- (Qplus_le_l x y (- x)%Q).
  assert (Hq1 : (x + - x == 0)%Q) by ring; rewrite Hq1.
  assert (Hq2 : (y + - x == y - x)%Q) by ring; rewrite Hq2.
  exact H.
Qed.

Lemma n46_Qlt_of_pos_sub : forall x y : Q, (0 < y - x)%Q -> (x < y)%Q.
Proof.
  intros x y H. rewrite <- (Qplus_lt_l x y (- x)%Q).
  assert (Hq1 : (x + - x == 0)%Q) by ring; rewrite Hq1.
  assert (Hq2 : (y + - x == y - x)%Q) by ring; rewrite Hq2.
  exact H.
Qed.

Lemma n46_Qnonneg_plus : forall a b : Q, (0 <= a)%Q -> (0 <= b)%Q -> (0 <= a + b)%Q.
Proof.
  intros a b Ha Hb.
  apply (Qle_trans _ (0 + 0)).
  - rewrite Qplus_0_r. unfold Qle; cbn [Qnum Qden]; lia.
  - apply Qplus_le_compat; assumption.
Qed.

Lemma n46_Qnonneg_plus_const : forall a : Q, (0 <= a)%Q -> forall c : Z,
  (0 <= c)%Z -> (0 <= a + (c # 1))%Q.
Proof.
  intros a Ha c Hc.
  apply (Qle_trans _ (a + 0)).
  - rewrite Qplus_0_r. exact Ha.
  - apply Qplus_le_compat; [apply Qle_refl | unfold Qle; cbn [Qnum Qden]; lia].
Qed.

(* ===== Section 1. Premise-carrier statement faces and general
   algebraic / interval-arithmetic theorems.  Label: [Program].
   Zero frozen transcendentals: transcendental identities are carried
   as explicit Set faces or general Q premises. ===== *)

(* ZZ2020 eq. (18) indicator cubic P(N) and its derivative dP(N). *)
Definition zz_P (N : Q) : Q :=
  (108 # 1) * N * N * N - (2359989 # 1) * N * N + (138304 # 1) * N - (2048 # 1).

Definition zz_dP (N : Q) : Q :=
  (324 # 1) * N * N - (4719978 # 1) * N + (138304 # 1).

(* OEIS A382497 cubic in x0 = 3 N / 8. *)
Definition oeis_A382497 (x : Q) : Q :=
  (96 # 1) * x * x * x - (786663 # 1) * x * x + (17288 # 1) * x - (96 # 1).

(* Shifted cubic P(21851 + t) in t = N - 21851 (reduces cancellation). *)
Definition zz_P_shifted (t : Q) : Q :=
  (((108 # 1) * t + (4719735 # 1)) * t + (51562948150 # 1)) * t - (35652683625 # 1).

Lemma n46_Qmorph_P : forall x y : Q, x == y -> zz_P x == zz_P y.
Proof. intros x y H. unfold zz_P. rewrite H. reflexivity. Qed.

Lemma n46_Qeq_lt_r : forall x y z : Q, x == y -> z < x -> z < y.
Proof.
  intros x y z Heq Hlt.
  unfold Qlt, Qeq in *.
  assert (Hx : (0 < Z.pos (Qden x))%Z) by lia.
  assert (Hy : (0 < Z.pos (Qden y))%Z) by lia.
  assert (Hxy : (0 < Z.pos (Qden x) * Z.pos (Qden y))%Z) by nia.
  assert (Hx2 : (0 < Z.pos (Qden x) * Z.pos (Qden x))%Z) by nia.
  assert (Hmul : ((Qnum z * Z.pos (Qden x)) * (Z.pos (Qden x) * Z.pos (Qden y))
                  < (Qnum x * Z.pos (Qden z)) * (Z.pos (Qden x) * Z.pos (Qden y)))%Z).
  { exact (proj1 (Z.mul_lt_mono_pos_r (Z.pos (Qden x) * Z.pos (Qden y))
                                       (Qnum z * Z.pos (Qden x)) (Qnum x * Z.pos (Qden z)) Hxy) Hlt). }
  assert (Hmul2 : ((Qnum z * Z.pos (Qden y)) * (Z.pos (Qden x) * Z.pos (Qden x))
                   < (Qnum y * Z.pos (Qden z)) * (Z.pos (Qden x) * Z.pos (Qden x)))%Z).
  { assert (Heq_mul : ((Qnum x * Z.pos (Qden z)) * (Z.pos (Qden x) * Z.pos (Qden y))
                        = (Qnum y * Z.pos (Qden z)) * (Z.pos (Qden x) * Z.pos (Qden x)))%Z).
     { transitivity ((Qnum x * Z.pos (Qden y)) * (Z.pos (Qden z) * Z.pos (Qden x)))%Z; [ring |].
        rewrite Heq. ring. }
     lia. }
  exact (proj2 (Z.mul_lt_mono_pos_r (Z.pos (Qden x) * Z.pos (Qden x))
                                    (Qnum z * Z.pos (Qden y)) (Qnum y * Z.pos (Qden z)) Hx2) Hmul2).
Qed.

Lemma n46_Qlt_eq_l : forall x y z : Q, x == y -> x < z -> y < z.
Proof.
  intros x y z Heq Hlt. unfold Qlt, Qeq in *.
  assert (Hx : (0 < Z.pos (Qden x))%Z) by lia.
  assert (Hy : (0 < Z.pos (Qden y))%Z) by lia.
  assert (Hz : (0 < Z.pos (Qden z))%Z) by lia.
  assert (Hxy2 : (0 < Z.pos (Qden y) * Z.pos (Qden z))%Z) by nia.
  assert (Hz2 : (0 < Z.pos (Qden z) * Z.pos (Qden z))%Z) by nia.
  assert (H1 : ((Qnum x * Z.pos (Qden z)) * (Z.pos (Qden y) * Z.pos (Qden z))
                < (Qnum z * Z.pos (Qden x)) * (Z.pos (Qden y) * Z.pos (Qden z)))%Z).
  { exact (proj1 (Z.mul_lt_mono_pos_r (Z.pos (Qden y) * Z.pos (Qden z))
                                       (Qnum x * Z.pos (Qden z)) (Qnum z * Z.pos (Qden x)) Hxy2) Hlt). }
  assert (H2 : ((Qnum y * Z.pos (Qden z)) * (Z.pos (Qden z) * Z.pos (Qden z))
                < (Qnum z * Z.pos (Qden y)) * (Z.pos (Qden z) * Z.pos (Qden z)))%Z).
  { assert (Hm : ((Qnum x * Z.pos (Qden y)) * (Z.pos (Qden z) * Z.pos (Qden z))
                   = (Qnum y * Z.pos (Qden x)) * (Z.pos (Qden z) * Z.pos (Qden z)))%Z)
       by (rewrite Heq; reflexivity).
     nia. }
  exact (proj2 (Z.mul_lt_mono_pos_r (Z.pos (Qden z) * Z.pos (Qden z))
                                    (Qnum y * Z.pos (Qden z)) (Qnum z * Z.pos (Qden y)) Hz2) H2).
Qed.

Lemma n46_Qeq_lt_l : forall x y z : Q, x == y -> z < y -> z < x.
Proof.
  intros x y z Heq Hlt. unfold Qlt, Qeq in *.
  assert (Hx : (0 < Z.pos (Qden x))%Z) by lia.
  assert (Hy : (0 < Z.pos (Qden y))%Z) by lia.
  assert (Hz : (0 < Z.pos (Qden z))%Z) by lia.
  assert (Hxy2 : (0 < Z.pos (Qden x) * Z.pos (Qden y))%Z) by nia.
  assert (Hy2 : (0 < Z.pos (Qden y) * Z.pos (Qden y))%Z) by nia.
  assert (H1 : ((Qnum z * Z.pos (Qden y)) * (Z.pos (Qden x) * Z.pos (Qden y))
                < (Qnum y * Z.pos (Qden z)) * (Z.pos (Qden x) * Z.pos (Qden y)))%Z).
  { exact (proj1 (Z.mul_lt_mono_pos_r (Z.pos (Qden x) * Z.pos (Qden y))
                                       (Qnum z * Z.pos (Qden y)) (Qnum y * Z.pos (Qden z)) Hxy2) Hlt). }
  assert (H2 : ((Qnum z * Z.pos (Qden x)) * (Z.pos (Qden y) * Z.pos (Qden y))
                < (Qnum x * Z.pos (Qden z)) * (Z.pos (Qden y) * Z.pos (Qden y)))%Z).
  { assert (Hm : ((Qnum y * Z.pos (Qden x)) * (Z.pos (Qden z) * Z.pos (Qden y))
                   = (Qnum x * Z.pos (Qden y)) * (Z.pos (Qden z) * Z.pos (Qden y)))%Z)
       by (rewrite <- Heq; reflexivity).
     nia. }
  exact (proj2 (Z.mul_lt_mono_pos_r (Z.pos (Qden y) * Z.pos (Qden y))
                                    (Qnum z * Z.pos (Qden x)) (Qnum x * Z.pos (Qden z)) Hy2) H2).
Qed.

Lemma n46_Qlt_eq_r : forall x y z : Q, x == y -> y < z -> x < z.
Proof.
  intros x y z Heq Hlt. unfold Qlt, Qeq in *.
  assert (Hx : (0 < Z.pos (Qden x))%Z) by lia.
  assert (Hy : (0 < Z.pos (Qden y))%Z) by lia.
  assert (Hz : (0 < Z.pos (Qden z))%Z) by lia.
  assert (Hxy2 : (0 < Z.pos (Qden x) * Z.pos (Qden z))%Z) by nia.
  assert (Hz2 : (0 < Z.pos (Qden z) * Z.pos (Qden z))%Z) by nia.
  assert (H1 : ((Qnum y * Z.pos (Qden z)) * (Z.pos (Qden x) * Z.pos (Qden z))
                < (Qnum z * Z.pos (Qden y)) * (Z.pos (Qden x) * Z.pos (Qden z)))%Z).
  { exact (proj1 (Z.mul_lt_mono_pos_r (Z.pos (Qden x) * Z.pos (Qden z))
                                       (Qnum y * Z.pos (Qden z)) (Qnum z * Z.pos (Qden y)) Hxy2) Hlt). }
  assert (H2 : ((Qnum x * Z.pos (Qden z)) * (Z.pos (Qden z) * Z.pos (Qden z))
                < (Qnum z * Z.pos (Qden x)) * (Z.pos (Qden z) * Z.pos (Qden z)))%Z).
  { assert (Hm : ((Qnum y * Z.pos (Qden x)) * (Z.pos (Qden z) * Z.pos (Qden z))
                   = (Qnum x * Z.pos (Qden y)) * (Z.pos (Qden z) * Z.pos (Qden z)))%Z)
       by (rewrite <- Heq; reflexivity).
     nia. }
  exact (proj2 (Z.mul_lt_mono_pos_r (Z.pos (Qden z) * Z.pos (Qden z))
                                    (Qnum x * Z.pos (Qden z)) (Qnum z * Z.pos (Qden x)) Hz2) H2).
Qed.

(* Premise-carrier Set face: rational bracket [N_lo, N_hi] isolating N3. *)
Definition zz_cubic_bracket_face (N_lo N_hi : Q) : Set :=
  @n46Id bool true
    (andb (n46Qlt_bool (zz_P N_lo) 0)
          (andb (n46Qlt_bool 0 (zz_P N_hi))
                (andb (Qle_bool (21851 # 1) N_lo)
                      (Qle_bool N_lo N_hi)))).

(* Premise-carrier Set face: explicit interval enclosure of mu. *)
Definition n46_mu_enclosure_face (L1 L2 P mu_lo mu_hi : Q) : Set :=
  @n46Id bool true
    (andb (n46Qlt_bool 0 (L2 - (8 # 1) + P))
          (andb (Qle_bool mu_lo ((3 # 1) * L1 / (L2 - (8 # 1) + P)))
                (Qle_bool ((3 # 1) * L1 / (L2 - (8 # 1) + P)) mu_hi))).

(* Premise-carrier Set face: explicit series-to-real bridge slot for Machin
   pi and Adams ln2 + atanh ln(x0/2^13).  No inhabitant is claimed here;
   the transcendental equalities stay explicit premises. *)
Definition n46_transcendental_bridge_face
  (pi_real ln2_real ln32_real lnx0r_real : Q)
  (pi_lo pi_hi ln2_lo ln2_hi ln32_lo ln32_hi lnx0r_lo lnx0r_hi : Q) : Set :=
  @n46Id bool true
    (andb (Qle_bool pi_lo pi_real)
          (andb (Qle_bool pi_real pi_hi)
                (andb (Qle_bool ln2_lo ln2_real)
                      (andb (Qle_bool ln2_real ln2_hi)
                            (andb (Qle_bool ln32_lo ln32_real)
                                  (andb (Qle_bool ln32_real ln32_hi)
                                        (andb (Qle_bool lnx0r_lo lnx0r_real)
                                              (Qle_bool lnx0r_real lnx0r_hi)))))))).

(* Theorem 1.1: exact rational identity linking ZZ2020 cubic (18) to OEIS A382497. *)
Theorem zz_P_eq_oeis_scaled : forall N : Q,
  zz_P N == (64 # 3) * oeis_A382497 ((3 # 8) * N).
Proof.
  intro N. unfold zz_P, oeis_A382497. ring.
Qed.

(* Theorem 1.2: exact shifted expansion P(21851 + t) = zz_P_shifted t. *)
Theorem zz_P_shifted_eq : forall t : Q,
  zz_P ((21851 # 1) + t) == zz_P_shifted t.
Proof.
  intro t. unfold zz_P, zz_P_shifted. ring.
Qed.

(* Theorem 1.3: strict monotonicity increment P(a + h) - P(a) = h * quad(a, h)
   with strictly positive factor quad(a, h) for all a >= 21851 and h > 0.
   Pure constructive algebra: zero calculus axioms. *)
Lemma zz_P_step_factor_pos : forall a h : Q,
  (21851 # 1 <= a)%Q -> (0 < h)%Q ->
  (0 < (108 # 1) * h * h + ((324 # 1) * a - (2359989 # 1)) * h + zz_dP a)%Q.
Proof.
  intros a h Ha Hh.
  assert (Ht : (0 <= a - (21851 # 1))%Q) by exact (n46_Qsub_nonneg _ _ Ha).
  set (t := a - (21851 # 1)) in *.
  assert (Hrew : ((108 # 1) * h * h + ((324 # 1) * a - (2359989 # 1)) * h + zz_dP a
                  == (108 # 1) * h * h + ((324 # 1) * t + (4719735 # 1)) * h
                      + ((324 # 1) * t * t + (9439470 # 1) * t + (51562948150 # 1)))%Q).
  { unfold zz_dP, t. ring. }
  rewrite Hrew.
  assert (Ht2 : (0 <= t * t)%Q) by (apply Qmult_le_0_compat; assumption).
  assert (Hp1 : (0 <= (108 # 1) * h * h)%Q).
  { apply Qmult_le_0_compat; [apply Qmult_le_0_compat; [unfold Qle; cbn [Qnum Qden]; lia | exact (Qlt_le_weak _ _ Hh)] | exact (Qlt_le_weak _ _ Hh)]. }
  assert (Hp2 : (0 <= ((324 # 1) * t + (4719735 # 1)) * h)%Q).
  { apply Qmult_le_0_compat; [| exact (Qlt_le_weak _ _ Hh)].
     apply n46_Qnonneg_plus_const.
     - apply Qmult_le_0_compat; [unfold Qle; cbn [Qnum Qden]; lia | exact Ht].
     - lia. }
  assert (Hp3 : (0 <= (324 # 1) * t * t + (9439470 # 1) * t)%Q).
  { apply n46_Qnonneg_plus.
     - apply Qmult_le_0_compat; [| exact Ht].
       apply Qmult_le_0_compat; [unfold Qle; cbn [Qnum Qden]; lia | exact Ht].
     - apply Qmult_le_0_compat; [unfold Qle; cbn [Qnum Qden]; lia | exact Ht]. }
  assert (Hsum : (0 <= (108 # 1) * h * h + ((324 # 1) * t + (4719735 # 1)) * h
                       + ((324 # 1) * t * t + (9439470 # 1) * t))%Q).
  { apply n46_Qnonneg_plus; [apply n46_Qnonneg_plus; [exact Hp1 | exact Hp2] | exact Hp3]. }
  assert (Hmid : (0 < (51562948150 # 1) + 0)%Q).
  { rewrite Qplus_0_r. unfold Qlt; cbn [Qnum Qden]; nia. }
  assert (Hr : (((108 # 1) * h * h + ((324 # 1) * t + (4719735 # 1)) * h)
                + ((324 # 1) * t * t + (9439470 # 1) * t + (51562948150 # 1))
                == (51562948150 # 1) + ((108 # 1) * h * h + ((324 # 1) * t + (4719735 # 1)) * h
                                        + ((324 # 1) * t * t + (9439470 # 1) * t)))%Q) by ring.
  assert (Hfin : ((51562948150 # 1) + 0
                  <= (108 # 1) * h * h + ((324 # 1) * t + (4719735 # 1)) * h
                     + ((324 # 1) * t * t + (9439470 # 1) * t + (51562948150 # 1)))%Q).
  { rewrite Hr.
     rewrite <- (Qplus_0_r (51562948150 # 1)) at 1.
     apply Qplus_le_compat; [apply Qle_refl | exact Hsum]. }
  exact (Qlt_le_trans _ _ _ Hmid Hfin).
Qed.

Theorem zz_P_strict_step : forall a h : Q,
  (21851 # 1 <= a)%Q -> (0 < h)%Q ->
  (zz_P a < zz_P (a + h))%Q.
Proof.
  intros a h Ha Hh.
  assert (Hdiff : (zz_P (a + h) - zz_P a
                   == h * ((108 # 1) * h * h + ((324 # 1) * a - (2359989 # 1)) * h + zz_dP a))%Q).
  { unfold zz_P, zz_dP. ring. }
  assert (Hprod : (0 < h * ((108 # 1) * h * h + ((324 # 1) * a - (2359989 # 1)) * h + zz_dP a))%Q).
  { apply Qmult_lt_0_compat; [exact Hh | apply zz_P_step_factor_pos; assumption]. }
  assert (Hsub : (0 < zz_P (a + h) - zz_P a)%Q).
  { rewrite Hdiff. exact Hprod. }
  rewrite <- (Qplus_lt_l (zz_P a) (zz_P (a + h)) (- zz_P a)%Q).
  assert (Hq1 : (zz_P a + - zz_P a == 0)%Q) by ring; rewrite Hq1.
  assert (Hq2 : (zz_P (a + h) + - zz_P a == zz_P (a + h) - zz_P a)%Q) by ring; rewrite Hq2.
  exact Hsub.
Qed.

(* Theorem 1.4: constructive root isolation -- any root N >= 21851 of P(N) == 0
   lies strictly inside any certified bracket (N_lo, N_hi). *)
Theorem cubic_root_strictly_inside : forall N_lo N_hi N : Q,
  zz_cubic_bracket_face N_lo N_hi ->
  (21851 # 1 <= N)%Q ->
  zz_P N == 0 ->
  (N_lo < N)%Q /\ (N < N_hi)%Q.
Proof.
  intros N_lo N_hi N Hbr HN Hroot.
  unfold zz_cubic_bracket_face in Hbr.
  assert (Hbr_eq : true = andb (n46Qlt_bool (zz_P N_lo) 0)
                               (andb (n46Qlt_bool 0 (zz_P N_hi))
                                     (andb (Qle_bool (21851 # 1) N_lo)
                                           (Qle_bool N_lo N_hi)))).
  { inversion Hbr; reflexivity. }
  clear Hbr. symmetry in Hbr_eq. rename Hbr_eq into Hbr.
  apply Bool.andb_true_iff in Hbr. destruct Hbr as [Hplo Hbr2].
  apply Bool.andb_true_iff in Hbr2. destruct Hbr2 as [Hphi Hbr3].
  apply Bool.andb_true_iff in Hbr3. destruct Hbr3 as [Hlo21851 Hlohi].
  unfold n46Qlt_bool in Hplo, Hphi.
  apply Z.ltb_lt in Hplo.
  apply Z.ltb_lt in Hphi.
  apply Qle_bool_iff in Hlo21851.
  apply Qle_bool_iff in Hlohi.
  unfold Qlt in Hplo, Hphi.
  assert (Hlt1 : (N_lo < N)%Q).
  { destruct (Qlt_le_dec N_lo N) as [Hyes | Hle]; [exact Hyes |].
     destruct (Qlt_le_dec N N_lo) as [Hlt | Heq].
     - exfalso.
       assert (Hhpos : (0 < N_lo - N)%Q) by exact (n46_Qpos_sub N N_lo Hlt).
       assert (Hstep : (zz_P N < zz_P (N + (N_lo - N)))%Q)
         by (apply zz_P_strict_step; assumption).
       assert (Harg : (zz_P N_lo == zz_P (N + (N_lo - N)))%Q) by (apply n46_Qmorph_P; ring).
       assert (Hlt_lo : (zz_P N < zz_P N_lo)%Q) by exact (n46_Qeq_lt_l _ _ _ Harg Hstep).
       assert (Hlt_0 : (zz_P N_lo < 0)%Q) by (unfold Qlt; exact Hplo).
       pose proof (Qlt_trans _ _ _ Hlt_lo Hlt_0) as Hbad.
       pose proof (n46_Qlt_eq_l _ _ _ Hroot Hbad) as Hcontra.
       exact (Qlt_irrefl _ Hcontra).
     - exfalso.
       assert (Hlt_0 : (zz_P N_lo < 0)%Q) by (unfold Qlt; exact Hplo).
       assert (Hplq : (zz_P N_lo < zz_P N)%Q) by exact (n46_Qeq_lt_l (zz_P N) 0 (zz_P N_lo) Hroot Hlt_0).
       assert (HN_eq : (zz_P N == zz_P N_lo)%Q) by (apply n46_Qmorph_P; exact (Qle_antisym _ _ Hle Heq)).
       pose proof (n46_Qeq_lt_r _ _ _ HN_eq Hplq) as Hcontra.
       exact (Qlt_irrefl _ Hcontra). }
  assert (Hlt2 : (N < N_hi)%Q).
  { destruct (Qlt_le_dec N N_hi) as [Hyes | Hle]; [exact Hyes |].
     destruct (Qlt_le_dec N_hi N) as [Hgt | Heq].
     - exfalso.
       assert (Hhpos : (0 < N - N_hi)%Q) by exact (n46_Qpos_sub N_hi N Hgt).
       assert (Hstep : (zz_P N_hi < zz_P (N_hi + (N - N_hi)))%Q)
         by (apply zz_P_strict_step; [exact (Qle_trans _ _ _ Hlo21851 Hlohi) | exact Hhpos]).
       assert (Harg : (zz_P (N_hi + (N - N_hi)) == zz_P N)%Q) by (apply n46_Qmorph_P; ring).
       assert (Hlt_hi : (zz_P N_hi < zz_P N)%Q) by exact (n46_Qeq_lt_r (zz_P (N_hi + (N - N_hi))) (zz_P N) (zz_P N_hi) Harg Hstep).
       assert (Hlt_0 : (0 < zz_P N_hi)%Q) by (unfold Qlt; exact Hphi).
       pose proof (Qlt_trans _ _ _ Hlt_0 Hlt_hi) as Hbad.
       pose proof (n46_Qeq_lt_r (zz_P N) 0 0 Hroot Hbad) as Hcontra.
       exact (Qlt_irrefl _ Hcontra).
     - exfalso.
       assert (Hlt_0 : (0 < zz_P N_hi)%Q) by (unfold Qlt; exact Hphi).
       assert (HN_eq : (zz_P N == zz_P N_hi)%Q) by (apply n46_Qmorph_P; exact (Qle_antisym _ _ Heq Hle)).
       assert (Hphq : (0 < zz_P N)%Q) by exact (n46_Qeq_lt_l (zz_P N) (zz_P N_hi) 0 HN_eq Hlt_0).
       pose proof (n46_Qeq_lt_r (zz_P N) 0 0 Hroot Hphq) as Hcontra.
       exact (Qlt_irrefl _ Hcontra). }
  split; assumption.
Qed.

(* Theorem 1.5: exact algebraic equivalence between the LIBRE-1 item 2 closed
   form 3*L1/(L2 - 8 + P) and 1 + sigma/tau with
   sigma = (3/2)*L1 - (1/2)*(L2 - 8 + P), tau = (1/2)*(L2 - 8 + P). *)
Theorem closed_form_eq_sigma_tau : forall L1 L2 P : Q,
  ~ (L2 - (8 # 1) + P == 0) ->
  (3 # 1) * L1 / (L2 - (8 # 1) + P)
  == (1 # 1) + (((3 # 2) * L1 - (1 # 2) * (L2 - (8 # 1) + P))
                / ((1 # 2) * (L2 - (8 # 1) + P))).
Proof.
  intros L1 L2 P Hden.
  assert (Htau : ~ ((1 # 2) * (L2 - (8 # 1) + P) == 0)).
  { intro Hz. apply Hden.
     assert (H2 : ((2 # 1) * ((1 # 2) * (L2 - (8 # 1) + P)) == (2 # 1) * 0)%Q)
       by (apply Qmult_comp; [reflexivity | exact Hz]).
     rewrite Qmult_0_r in H2.
     assert (H3 : ((2 # 1) * ((1 # 2) * (L2 - (8 # 1) + P)) == L2 - (8 # 1) + P)%Q) by ring.
     rewrite H3 in H2. exact H2. }
  unfold Qdiv.
  assert (Hinv : (/ (L2 - (8 # 1) + P) == (1 # 2) * / ((1 # 2) * (L2 - (8 # 1) + P)))%Q).
  { field. exact Hden. }
  transitivity ((3 # 1) * L1 * ((1 # 2) * / ((1 # 2) * (L2 - (8 # 1) + P))))%Q;
    [apply Qmult_comp; [reflexivity | exact Hinv] |].
  transitivity ((3 # 2) * L1 * / ((1 # 2) * (L2 - (8 # 1) + P)))%Q; [ring |].
  set (u := (1 # 2) * (L2 - (8 # 1) + P)) in *.
  assert (H1 : (u * / u == 1)%Q) by (apply Qmult_inv_r; exact Htau).
  transitivity ((((3 # 2) * L1 - u) * / u) + (u * / u))%Q.
  - ring.
  - transitivity ((((3 # 2) * L1 - u) * / u) + (1 # 1))%Q.
    + apply Qplus_comp; [reflexivity | exact H1].
    + ring.
Qed.

(* Theorem 1.6: general Q-interval arithmetic propagation soundness for the
   closed-form quotient mu = 3*L1 / (L2 - 8 + P). *)
Lemma Qinv_pos_of_pos : forall c : Q, (0 < c)%Q -> (0 < / c)%Q.
Proof.
  intros [cn cd] Hc.
  unfold Qlt, Qinv in *. cbn [Qnum Qden] in *.
  assert (Hcn : (0 < cn)%Z) by lia.
  assert (Hcd : (0 < Z.pos cd)%Z) by lia.
  destruct cn as [| p | p]; try lia.
  cbn [Qnum Qden] in *. lia.
Qed.

Lemma Qdiv_le_mono_l_pos : forall a b c : Q,
  (0 <= a)%Q -> (a <= b)%Q -> (0 < c)%Q ->
  (a / c <= b / c)%Q.
Proof.
  intros a b c Ha Hab Hc.
  unfold Qdiv.
  apply Qmult_le_compat_r.
  - exact Hab.
  - exact (Qlt_le_weak _ _ (Qinv_pos_of_pos c Hc)).
Qed.

Lemma Qdiv_le_mono_r_pos : forall a c d : Q,
  (0 <= a)%Q -> (0 < c)%Q -> (c <= d)%Q ->
  (a / d <= a / c)%Q.
Proof.
  intros a c d Ha Hc Hcd.
  unfold Qdiv.
  assert (Hinv_cmp : (/ d <= / c)%Q).
  { unfold Qle, Qinv. destruct c as [cn cd], d as [dn dd].
     unfold Qlt in Hc; unfold Qle in Hcd; cbn [Qnum Qden] in *.
     assert (Hcn : (0 < cn)%Z) by lia.
     assert (Hdn : (0 < dn)%Z) by nia.
     assert (Hcdn : (0 < Z.pos cd)%Z) by lia.
     assert (Hddn : (0 < Z.pos dd)%Z) by lia.
     destruct cn as [| cp | cp], dn as [| dp | dp]; try lia.
     cbn [Qnum Qden] in *. nia. }
  rewrite (Qmult_comm a (/ d)), (Qmult_comm a (/ c)).
  apply Qmult_le_compat_r; [exact Hinv_cmp | exact Ha].
Qed.

Theorem mu_closed_iv_sound :
  forall L1_lo L1_hi L2_lo L2_hi P_lo P_hi L1 L2 P : Q,
    (0 <= L1_lo)%Q -> (L1_lo <= L1_hi)%Q ->
    (L2_lo <= L2_hi)%Q -> (P_lo <= P_hi)%Q ->
    (0 < L2_lo - (8 # 1) + P_lo)%Q ->
    (L1_lo <= L1)%Q -> (L1 <= L1_hi)%Q ->
    (L2_lo <= L2)%Q -> (L2 <= L2_hi)%Q ->
    (P_lo <= P)%Q -> (P <= P_hi)%Q ->
    ((3 # 1) * L1_lo / (L2_hi - (8 # 1) + P_hi)
      <= (3 # 1) * L1 / (L2 - (8 # 1) + P))%Q
    /\ ((3 # 1) * L1 / (L2 - (8 # 1) + P)
        <= (3 # 1) * L1_hi / (L2_lo - (8 # 1) + P_lo))%Q.
Proof.
  intros L1_lo L1_hi L2_lo L2_hi P_lo P_hi L1 L2 P
         H1lo0 H1lohi H2lohi Hplohi Hden_lo
         H1a H1b H2a H2b Hpa Hpb.
  assert (Hnum_lo : (0 <= (3 # 1) * L1_lo)%Q).
  { apply Qmult_le_0_compat; [unfold Qle; cbn [Qnum Qden]; lia | exact H1lo0]. }
  assert (Hnum_cmp : ((3 # 1) * L1_lo <= (3 # 1) * L1)%Q).
  { rewrite (Qmult_comm (3 # 1) L1_lo), (Qmult_comm (3 # 1) L1).
     apply Qmult_le_compat_r; [exact H1a | unfold Qle; cbn [Qnum Qden]; lia]. }
  assert (Hnum_cmp2 : ((3 # 1) * L1 <= (3 # 1) * L1_hi)%Q).
  { rewrite (Qmult_comm (3 # 1) L1), (Qmult_comm (3 # 1) L1_hi).
     apply Qmult_le_compat_r; [exact H1b | unfold Qle; cbn [Qnum Qden]; lia]. }
  assert (Hden_hi_pos : (0 < L2_hi - (8 # 1) + P_hi)%Q).
  { apply (Qlt_le_trans _ (L2_lo - (8 # 1) + P_lo)); [exact Hden_lo |].
     apply Qplus_le_compat; [apply Qplus_le_compat; [exact H2lohi | apply Qle_refl] | exact Hplohi]. }
  assert (Hden_mid_ge : (L2_lo - (8 # 1) + P_lo <= L2 - (8 # 1) + P)%Q).
  { apply Qplus_le_compat; [apply Qplus_le_compat; [exact H2a | apply Qle_refl] | exact Hpa]. }
  assert (Hden_mid_le : (L2 - (8 # 1) + P <= L2_hi - (8 # 1) + P_hi)%Q).
  { apply Qplus_le_compat; [apply Qplus_le_compat; [exact H2b | apply Qle_refl] | exact Hpb]. }
  split.
  - apply (Qle_trans _ ((3 # 1) * L1_lo / (L2 - (8 # 1) + P))).
    + apply (Qdiv_le_mono_r_pos ((3 # 1) * L1_lo) (L2 - (8 # 1) + P) (L2_hi - (8 # 1) + P_hi));
        [exact Hnum_lo | exact (Qlt_le_trans _ _ _ Hden_lo Hden_mid_ge) | exact Hden_mid_le].
    + apply Qdiv_le_mono_l_pos;
        [exact Hnum_lo | exact Hnum_cmp | exact (Qlt_le_trans _ _ _ Hden_lo Hden_mid_ge)].
  - apply (Qle_trans _ ((3 # 1) * L1_hi / (L2 - (8 # 1) + P))).
    + apply Qdiv_le_mono_l_pos;
        [exact (Qle_trans _ _ _ Hnum_lo Hnum_cmp) | exact Hnum_cmp2 | exact (Qlt_le_trans _ _ _ Hden_lo Hden_mid_ge)].
    + apply (Qdiv_le_mono_r_pos ((3 # 1) * L1_hi) (L2_lo - (8 # 1) + P_lo) (L2 - (8 # 1) + P));
        [exact (Qle_trans _ _ _ Hnum_lo (Qle_trans _ _ _ Hnum_cmp Hnum_cmp2)) | exact Hden_lo | exact Hden_mid_ge].
Qed.

(* Theorem 1.7: constructive sqrt bracket soundness -- if s_lo^2 < 3 < s_hi^2
   with 0 < s_lo <= s_hi, then any s in [s_lo, s_hi] with s^2 == 3 satisfies
   s_lo < s < s_hi. *)
Theorem sqrt_bracket_strict : forall s_lo s_hi s : Q,
  (0 < s_lo)%Q -> (s_lo <= s_hi)%Q ->
  (s_lo * s_lo < 3)%Q -> (3 < s_hi * s_hi)%Q ->
  (s_lo <= s)%Q -> (s <= s_hi)%Q ->
  s * s == 3 ->
  (s_lo < s)%Q /\ (s < s_hi)%Q.
Proof.
  intros s_lo s_hi s Hlo0 Hlohi Hsqlo Hsqhi Hs1 Hs2 Hsq.
  split.
  - destruct (Qlt_le_dec s_lo s) as [Hlt | Hge]; [exact Hlt |].
    exfalso.
    assert (Heq : (s == s_lo)%Q) by exact (Qle_antisym _ _ Hge Hs1).
    assert (Hsq_eq : (s * s == s_lo * s_lo)%Q)
      by (apply Qmult_comp; exact Heq).
    pose proof (n46_Qlt_eq_r (s * s) (s_lo * s_lo) 3 Hsq_eq Hsqlo) as Hlt3.
    pose proof (n46_Qlt_eq_l (s * s) 3 3 Hsq Hlt3) as Hcontra.
    exact (Qlt_irrefl _ Hcontra).
  - destruct (Qlt_le_dec s s_hi) as [Hlt | Hge]; [exact Hlt |].
    exfalso.
    assert (Heq : (s_hi == s)%Q) by exact (Qle_antisym _ _ Hge Hs2).
    assert (Hsq_eq : (s_hi * s_hi == s * s)%Q).
    {{ apply Qmult_comp; exact Heq. }}
    pose proof (n46_Qeq_lt_r (s_hi * s_hi) (s * s) 3 Hsq_eq Hsqhi) as Hgt3.
    pose proof (n46_Qeq_lt_r (s * s) 3 3 Hsq Hgt3) as Hcontra.
    exact (Qlt_irrefl _ Hcontra).
Qed.

(* Theorem 1.8: constructive Cauchy contraction for the atanh geometric
   majorant tail R_m(q) = 2*q^2 / ((2m+1) * q^(2m+1) * (q^2 - 1)) with q >= 2. *)
Definition atanh_term (q : Z) (k : nat) : Q :=
  (2 # 1) / (inject_Z (Z.of_nat (2 * k + 1)%nat) * inject_Z (q ^ (Z.of_nat (2 * k + 1))%Z)%Z).

Definition atanh_tail_ub (q : Z) (m : nat) : Q :=
  ((2 * q * q)%Z # 1) /
  (inject_Z (Z.of_nat (2 * m + 1)%nat) * inject_Z (q ^ (Z.of_nat (2 * m + 1))%Z)%Z * inject_Z (q * q - 1)%Z%Z).

Lemma Zpower_pos_q : forall q : Z, (2 <= q)%Z -> forall e : nat,
  (0 < q ^ (Z.of_nat e)%Z)%Z.
Proof.
  intros q Hq e.
  induction e as [|k IH].
  - simpl. lia.
  - replace (Z.of_nat (S k)) with (Z.of_nat k + 1)%Z by lia.
    rewrite Z.pow_add_r by lia.
    rewrite Z.pow_1_r.
    assert (Hq0 : (0 < q)%Z) by lia.
    nia.
Qed.

Lemma n46_Qmult_neq0 : forall x y : Q,
  ~ (x == 0) -> ~ (y == 0) -> ~ (x * y == 0).
Proof. intros x y Hx Hy Hz. apply Qmult_integral in Hz. destruct Hz; contradiction. Qed.

Lemma Qinv_mult_pos : forall x y : Q,
  ~ (x == 0) -> ~ (y == 0) -> / (x * y) == / x * / y.
Proof.
  intros x y Hx Hy.
  assert (Hxy : ~ (x * y == 0)).
  { intro Hz. apply Qmult_integral in Hz. destruct Hz; contradiction. }
  field. split; assumption.
Qed.

Theorem atanh_tail_contraction : forall q : Z, (2 <= q)%Z -> forall m : nat,
  (atanh_term q m + atanh_tail_ub q (S m) < atanh_tail_ub q m)%Q.
Proof.
  intros q Hq m.
  unfold atanh_term, atanh_tail_ub.
  set (A := inject_Z (q ^ (Z.of_nat (2 * m + 1))%Z)).
  set (B := inject_Z (Z.of_nat (2 * m + 1))).
  set (C := inject_Z (Z.of_nat (2 * (S m) + 1)%nat)).
  set (D := inject_Z (q * q - 1)%Z).
  set (Q2 := inject_Z (q * q)%Z).
  assert (Hq0 : (0 < q)%Z) by lia.
  assert (Hqq : (0 < q * q)%Z) by nia.
  assert (Hqq1 : (0 < q * q - 1)%Z) by lia.
  assert (HA : (0 < A)%Q).
  { unfold A; pose proof (Zpower_pos_q q Hq (2 * m + 1)%nat) as Hpos.
     unfold inject_Z, Qlt; cbn [Qnum Qden]; rewrite !Z.mul_1_r. exact Hpos. }
  assert (HAne : ~ (A == 0)).
  { intro Hz. pose proof HA as H1. unfold inject_Z, Qlt in H1; cbn [Qnum Qden] in H1; rewrite !Z.mul_1_r in H1.
     unfold inject_Z, Qeq in Hz; cbn [Qnum Qden] in Hz; rewrite !Z.mul_1_r in Hz. lia. }
  assert (HB : (0 < B)%Q) by (unfold B, inject_Z, Qlt; cbn [Qnum Qden]; rewrite !Z.mul_1_r; lia).
  assert (HBne : ~ (B == 0)).
  { intro Hz. pose proof HB as H1. unfold inject_Z, Qlt in H1; cbn [Qnum Qden] in H1; rewrite !Z.mul_1_r in H1.
     unfold inject_Z, Qeq in Hz; cbn [Qnum Qden] in Hz; rewrite !Z.mul_1_r in Hz. lia. }
  assert (HC : (0 < C)%Q) by (unfold C, inject_Z, Qlt; cbn [Qnum Qden]; rewrite !Z.mul_1_r; lia).
  assert (HCne : ~ (C == 0)).
  { intro Hz. pose proof HC as H1. unfold inject_Z, Qlt in H1; cbn [Qnum Qden] in H1; rewrite !Z.mul_1_r in H1.
     unfold inject_Z, Qeq in Hz; cbn [Qnum Qden] in Hz; rewrite !Z.mul_1_r in Hz. lia. }
  assert (HD : (0 < D)%Q) by (unfold D, inject_Z, Qlt; cbn [Qnum Qden]; rewrite !Z.mul_1_r; lia).
  assert (HDne : ~ (D == 0)).
  { intro Hz. pose proof HD as H1. unfold inject_Z, Qlt in H1; cbn [Qnum Qden] in H1; rewrite !Z.mul_1_r in H1.
     unfold inject_Z, Qeq in Hz; cbn [Qnum Qden] in Hz; rewrite !Z.mul_1_r in Hz. lia. }
  assert (HQ2 : (0 < Q2)%Q) by (unfold Q2, inject_Z, Qlt; cbn [Qnum Qden]; rewrite !Z.mul_1_r; exact Hqq).
  assert (HQ2ne : ~ (Q2 == 0)).
  { intro Hz. pose proof HQ2 as H1. unfold inject_Z, Qlt in H1; cbn [Qnum Qden] in H1; rewrite !Z.mul_1_r in H1.
     unfold inject_Z, Qeq in Hz; cbn [Qnum Qden] in Hz; rewrite !Z.mul_1_r in Hz. lia. }
  assert (HBC : (B < C)%Q) by (unfold B, C, inject_Z, Qlt; cbn [Qnum Qden]; rewrite !Z.mul_1_r; lia).
  assert (Hpow : (inject_Z (q ^ (Z.of_nat (2 * (S m) + 1)%nat)%Z) == A * Q2)%Q).
  { unfold A, Q2.
     assert (Hqq_q : (inject_Z (q * q)%Z == inject_Z q * inject_Z q)%Q).
     { unfold inject_Z, Qeq, Qmult; cbn [Qnum Qden]; lia. }
     rewrite Hqq_q.
     replace (2 * (S m) + 1)%nat with ((2 * m + 1) + 2)%nat by lia.
     replace (Z.of_nat ((2 * m + 1) + 2)) with (Z.of_nat (2 * m + 1) + 2)%Z by lia.
     rewrite Z.pow_add_r by lia.
     replace 2%Z with (1 + 1)%Z by reflexivity.
     rewrite Z.pow_add_r by lia.
     rewrite !Z.pow_1_r.
     unfold inject_Z, Qeq, Qmult; cbn [Qnum Qden]; rewrite !Z.mul_1_r; reflexivity. }
  rewrite Hpow.
  unfold Qdiv.
  assert (Hinv_CAQ : (/ (C * (A * Q2)) == / C * / (A * Q2))%Q).
  { apply Qinv_mult_pos; [exact HCne | apply n46_Qmult_neq0; assumption]. }
  assert (Hinv_AQ : (/ (A * Q2) == / A * / Q2)%Q).
  { apply Qinv_mult_pos; [exact HAne | exact HQ2ne]. }
  assert (Hinv_BA : (/ (B * A) == / B * / A)%Q).
  { apply Qinv_mult_pos; [exact HBne | exact HAne]. }
  assert (Hinv_CAD : (/ (C * (A * Q2) * D) == / (C * (A * Q2)) * / D)%Q).
  { apply Qinv_mult_pos; [apply n46_Qmult_neq0; [exact HCne | apply n46_Qmult_neq0; assumption] | exact HDne]. }
  assert (Hinv_BAD : (/ (B * A * D) == / (B * A) * / D)%Q).
  { apply Qinv_mult_pos; [apply n46_Qmult_neq0; assumption | exact HDne]. }
  assert (H1 : ((2 # 1) * / (B * A) + (2 * Q2) * / (C * (A * Q2) * D)
                == (2 # 1) * / B * / A + (2 * Q2) * / C * / A * / Q2 * / D)%Q).
  { rewrite Hinv_CAD, Hinv_CAQ, Hinv_AQ, Hinv_BA. ring. }
  assert (H2 : ((2 * Q2) * / (B * A * D) == (2 * Q2) * / B * / A * / D)%Q).
  { rewrite Hinv_BAD, Hinv_BA. ring. }
  assert (HinvA : (0 < / A)%Q) by exact (Qinv_pos_of_pos A HA).
  assert (HinvB : (0 < / B)%Q) by exact (Qinv_pos_of_pos B HB).
  assert (HinvC : (0 < / C)%Q) by exact (Qinv_pos_of_pos C HC).
  assert (HinvD : (0 < / D)%Q) by exact (Qinv_pos_of_pos D HD).
  assert (HinvBC : (/ C < / B)%Q).
  { unfold Qlt, Qinv. destruct B as [bn bd], C as [cn cd].
     unfold Qlt in HB, HC, HBC; cbn [Qnum Qden] in *.
     assert (Hbn : (0 < bn)%Z) by lia.
     assert (Hcn : (0 < cn)%Z) by lia.
     assert (Hbd : (0 < Z.pos bd)%Z) by lia.
     assert (Hcd : (0 < Z.pos cd)%Z) by lia.
     destruct bn as [| bp | bp], cn as [| cp | cp]; try lia.
     cbn [Qnum Qden] in *. nia. }
  set (X := (2 # 1) * / B * / A).
  set (Y := (2 * Q2) * / B * / A * / D).
  set (Zt := (2 * Q2) * / C * / A * / Q2 * / D).
  assert (Hsub : (Q2 - D == 1)%Q) by (unfold Q2, D, inject_Z, Qminus, Qplus, Qopp, Qeq; cbn [Qnum Qden]; lia).
  assert (Hdiff : (Y - (X + Zt) == (2 # 1) * / A * / D * (/ B - / C))%Q).
  { unfold X, Y, Zt.
     assert (Hstep1 : ((2 * Q2) * / B * / A * / D
                       - ((2 # 1) * / B * / A + (2 * Q2) * / C * / A * / Q2 * / D)
                       == (2 # 1) * / A * / D * ((Q2 - D) * / B - / C))%Q).
     { field. repeat split; assumption. }
     rewrite Hstep1, Hsub. ring. }
  assert (Hpos2 : (0 < (2 # 1) * / A * / D * (/ B - / C))%Q).
  { apply Qmult_lt_0_compat;
       [apply Qmult_lt_0_compat;
         [apply Qmult_lt_0_compat; [unfold Qlt; cbn [Qnum Qden]; lia | exact HinvA]
         | exact HinvD]
       | exact (n46_Qpos_sub _ _ HinvBC)]. }
  assert (Hpos_diff : (0 < Y - (X + Zt))%Q) by exact (n46_Qeq_lt_l _ _ _ Hdiff Hpos2).
  assert (Hmain : ((2 # 1) * / B * / A + (2 * Q2) * / C * / A * / Q2 * / D
                   < (2 * Q2) * / B * / A * / D)%Q).
  { pose proof Hpos_diff as Hpd. unfold X, Y, Zt in Hpd.
     apply n46_Qlt_of_pos_sub. exact Hpd. }
  pose proof (n46_Qlt_eq_r _ _ _ H1 Hmain) as Hstep1.
  pose proof (n46_Qeq_lt_l _ _ _ H2 Hstep1) as Hdone.
  assert (H2q : (((2 * q * q)%Z # 1) == (2 # 1) * inject_Z (q * q)%Z)%Q) by (unfold inject_Z, Qeq, Qmult; cbn [Qnum Qden]; lia).
  unfold A, B, C, D, Q2, Y. rewrite H2q. exact Hdone.
Qed.

(* Theorem 1.9: alternating Machin atan term strict monotonicity and
   nested-interval contraction step. *)
Definition atan_term (q : Z) (k : nat) : Q :=
  (1 # 1) / (inject_Z (Z.of_nat (2 * k + 1)%nat) * inject_Z (q ^ (Z.of_nat (2 * k + 1))%Z)%Z).

Theorem atan_term_strict_dec : forall q : Z, (2 <= q)%Z -> forall k : nat,
  (atan_term q (S k) < atan_term q k)%Q.
Proof.
  intros q Hq k.
  unfold atan_term, Qdiv.
  assert (Hq0 : (0 < q)%Z) by lia.
  set (d1 := inject_Z (Z.of_nat (2 * k + 1)%nat) * inject_Z (q ^ (Z.of_nat (2 * k + 1))%Z)%Z).
  set (d2 := inject_Z (Z.of_nat (2 * S k + 1)%nat) * inject_Z (q ^ (Z.of_nat (2 * S k + 1)%nat)%Z)%Z).
  assert (Hpow : (inject_Z (q ^ (Z.of_nat (2 * S k + 1)%nat)%Z)
                  == inject_Z (q ^ (Z.of_nat (2 * k + 1))%Z)%Z * inject_Z (q * q)%Z)%Q).
  { assert (Hqq_q : (inject_Z (q * q)%Z == inject_Z q * inject_Z q)%Q).
     { unfold inject_Z, Qeq, Qmult; cbn [Qnum Qden]; rewrite !Z.mul_1_r; reflexivity. }
     rewrite Hqq_q.
     replace (2 * S k + 1)%nat with ((2 * k + 1) + 2)%nat by lia.
     replace (Z.of_nat ((2 * k + 1) + 2)%nat) with (Z.of_nat (2 * k + 1) + 2)%Z by lia.
     rewrite Z.pow_add_r by lia.
     replace 2%Z with (1 + 1)%Z by reflexivity.
     rewrite Z.pow_add_r by lia.
     rewrite !Z.pow_1_r.
     unfold inject_Z, Qeq, Qmult; cbn [Qnum Qden]; rewrite !Z.mul_1_r; reflexivity. }
  assert (Hd1_lt_d2 : (d1 < d2)%Q).
  { unfold d1, d2.
     rewrite Hpow.
     set (u := inject_Z (Z.of_nat (2 * k + 1)%nat)).
     set (v := inject_Z (Z.of_nat (2 * S k + 1)%nat)).
     set (w := inject_Z (q ^ (Z.of_nat (2 * k + 1))%Z)%Z).
     set (z := inject_Z (q * q)%Z).
     assert (Hw : (0 < w)%Q).
     { unfold w. pose proof (Zpower_pos_q q Hq (2 * k + 1)%nat) as Hp.
        unfold inject_Z, Qlt; cbn [Qnum Qden]; rewrite !Z.mul_1_r. exact Hp. }
     assert (Hz : (2 < z)%Q).
     { unfold z. assert (Hqq : (2 < q * q)%Z) by nia.
        unfold inject_Z, Qlt; cbn [Qnum Qden]; rewrite !Z.mul_1_r. exact Hqq. }
     assert (Huv : (u < v)%Q).
     { unfold u, v, inject_Z, Qlt; cbn [Qnum Qden]; rewrite !Z.mul_1_r. lia. }
     assert (Hwz : (0 < w * z)%Q).
     { apply Qmult_lt_0_compat; [exact Hw |].
        assert (H2z : ((2 # 1) < z)%Q) by exact Hz.
        assert (H02 : (0 < 2 # 1)%Q) by (unfold Qlt; cbn [Qnum Qden]; lia).
        exact (Qlt_trans _ _ _ H02 H2z). }
     assert (H1s : (u * w < v * w)%Q).
     { assert (Hdiff_w : (v * w - u * w == (v - u) * w)%Q) by ring.
        assert (Hpos_w : (0 < (v - u) * w)%Q)
          by (apply Qmult_lt_0_compat; [exact (n46_Qpos_sub _ _ Huv) | exact Hw]).
        pose proof (n46_Qeq_lt_r _ _ _ (Qeq_sym _ _ Hdiff_w) Hpos_w) as Hpos_sub.
        apply n46_Qlt_of_pos_sub. exact Hpos_sub. }
     assert (H2s : (v * w < v * (w * z))%Q).
     { assert (Hvw : (0 < v * w)%Q).
        { unfold v, w; pose proof (Zpower_pos_q q Hq (2 * k + 1)%nat) as Hp.
           apply Qmult_lt_0_compat.
           - unfold inject_Z, Qlt; cbn [Qnum Qden]; rewrite !Z.mul_1_r; lia.
           - unfold inject_Z, Qlt; cbn [Qnum Qden]; rewrite !Z.mul_1_r; exact Hp. }
        assert (H0_z1 : (0 < z - (1 # 1))%Q).
        { assert (H12 : ((1 # 1) < 2 # 1)%Q) by (unfold Qlt; cbn [Qnum Qden]; lia).
           assert (Hz_gt1 : ((1 # 1) < z)%Q) by exact (Qlt_trans _ _ _ H12 Hz).
           exact (n46_Qpos_sub _ _ Hz_gt1). }
        assert (Hdiff_vw : (v * (w * z) - v * w == (v * w) * (z - (1 # 1)))%Q) by ring.
        assert (Hpos_z1 : (0 < (v * w) * (z - (1 # 1)))%Q)
          by (apply Qmult_lt_0_compat; assumption).
        pose proof (n46_Qeq_lt_r _ _ _ (Qeq_sym _ _ Hdiff_vw) Hpos_z1) as Hpos_vw.
        apply n46_Qlt_of_pos_sub. exact Hpos_vw. }
     exact (Qlt_trans _ _ _ H1s H2s). }
  assert (Hd1_pos : (0 < Qnum d1)%Z).
  { unfold d1, inject_Z, Qmult; cbn [Qnum Qden].
     pose proof (Zpower_pos_q q Hq (2 * k + 1)%nat) as Hp. nia. }
  assert (Hinv : (/ d2 < / d1)%Q).
  { unfold Qlt, Qinv. destruct d1 as [n1 p1], d2 as [n2 p2].
     unfold Qlt in Hd1_lt_d2; cbn [Qnum Qden] in *.
     assert (Hn1 : (0 < n1)%Z) by exact Hd1_pos.
     assert (Hn2 : (0 < n2)%Z) by lia.
     assert (Hp1 : (0 < Z.pos p1)%Z) by lia.
     assert (Hp2 : (0 < Z.pos p2)%Z) by lia.
     destruct n1 as [| q1 | q1], n2 as [| q2 | q2]; try lia.
     cbn [Qnum Qden] in *. nia. }
  rewrite !Qmult_1_l. exact Hinv.
Qed.

Theorem atan_nested_step : forall (q : Z) (r : nat) (S_even atan_val : Q),
  (2 <= q)%Z ->
  (S_even < atan_val)%Q ->
  (atan_val < S_even + atan_term q (2 * r))%Q ->
  let S_next := S_even + atan_term q (2 * r) - atan_term q (2 * r + 1) in
  ((S_even < S_next)%Q
  /\ (S_next < S_even + atan_term q (2 * r))%Q
  /\ (S_next < S_next + atan_term q (2 * (S r)))%Q
  /\ (S_next + atan_term q (2 * (S r)) < S_even + atan_term q (2 * r))%Q).
Proof.
  intros q r S_even atan_val Hq Hlo Hhi.
  assert (Hpos_odd : (0 < atan_term q (2 * r + 1))%Q).
  { unfold atan_term, Qdiv.
     set (d := inject_Z (Z.of_nat (2 * (2 * r + 1) + 1)%nat)
               * inject_Z (q ^ (Z.of_nat (2 * (2 * r + 1) + 1)%nat)%Z)%Z).
     assert (Hd_pos : (0 < d)%Q).
     { unfold d.
        pose proof (Zpower_pos_q q Hq (2 * (2 * r + 1) + 1)%nat) as Hp.
        apply Qmult_lt_0_compat.
        - unfold inject_Z, Qlt; cbn [Qnum Qden]; rewrite !Z.mul_1_r; lia.
        - unfold inject_Z, Qlt; cbn [Qnum Qden]; rewrite !Z.mul_1_r; exact Hp. }
     assert (Hinv_d : (0 < / d)%Q) by exact (Qinv_pos_of_pos d Hd_pos).
     rewrite Qmult_1_l. exact Hinv_d. }
  assert (Hdec0 : (atan_term q (2 * r + 1) < atan_term q (2 * r))%Q).
  { pose proof (atan_term_strict_dec q Hq (2 * r)) as Hsd0.
     replace (S (2 * r))%nat with (2 * r + 1)%nat in Hsd0 by lia.
     exact Hsd0. }
  assert (Hdec : (atan_term q (2 * r + 2) < atan_term q (2 * r + 1))%Q).
  { pose proof (atan_term_strict_dec q Hq (2 * r + 1)) as Hsd.
     replace (S (2 * r + 1))%nat with (2 * r + 2)%nat in Hsd by lia.
     exact Hsd. }
  assert (Hpos_a2 : (0 < atan_term q (2 * r + 2))%Q).
  { unfold atan_term, Qdiv.
     set (d := inject_Z (Z.of_nat (2 * (2 * r + 2) + 1)%nat)
               * inject_Z (q ^ (Z.of_nat (2 * (2 * r + 2) + 1)%nat)%Z)%Z).
     assert (Hd_pos : (0 < d)%Q).
     { unfold d.
        pose proof (Zpower_pos_q q Hq (2 * (2 * r + 2) + 1)%nat) as Hp.
        apply Qmult_lt_0_compat.
        - unfold inject_Z, Qlt; cbn [Qnum Qden]; rewrite !Z.mul_1_r; lia.
        - unfold inject_Z, Qlt; cbn [Qnum Qden]; rewrite !Z.mul_1_r; exact Hp. }
     assert (Hinv_d : (0 < / d)%Q) by exact (Qinv_pos_of_pos d Hd_pos).
     rewrite Qmult_1_l. exact Hinv_d. }
  cbv zeta.
  set (S_next := S_even + atan_term q (2 * r) - atan_term q (2 * r + 1)).
  split; [ | split; [ | split ] ].
  - apply n46_Qlt_of_pos_sub.
    pose proof (n46_Qpos_sub _ _ Hdec0) as Hp.
    assert (Heq : (S_next - S_even == atan_term q (2 * r) - atan_term q (2 * r + 1))%Q)
      by (unfold S_next; ring).
    exact (n46_Qeq_lt_l (S_next - S_even) (atan_term q (2 * r) - atan_term q (2 * r + 1)) 0 Heq Hp).
  - apply n46_Qlt_of_pos_sub.
    assert (Heq : ((S_even + atan_term q (2 * r)) - S_next == atan_term q (2 * r + 1))%Q)
      by (unfold S_next; ring).
    exact (n46_Qeq_lt_l ((S_even + atan_term q (2 * r)) - S_next) (atan_term q (2 * r + 1)) 0 Heq Hpos_odd).
  - replace (2 * (S r))%nat with (2 * r + 2)%nat by lia.
    apply n46_Qlt_of_pos_sub.
    assert (Heq : ((S_next + atan_term q (2 * r + 2)) - S_next == atan_term q (2 * r + 2))%Q)
      by ring.
    exact (n46_Qeq_lt_l ((S_next + atan_term q (2 * r + 2)) - S_next)
                        (atan_term q (2 * r + 2)) 0 Heq Hpos_a2).
  - replace (2 * (S r))%nat with (2 * r + 2)%nat by lia.
    apply n46_Qlt_of_pos_sub.
    pose proof (n46_Qpos_sub _ _ Hdec) as Hp.
    assert (Heq : ((S_even + atan_term q (2 * r)) - (S_next + atan_term q (2 * r + 2))
                   == atan_term q (2 * r + 1) - atan_term q (2 * r + 2))%Q)
      by (unfold S_next; ring).
    exact (n46_Qeq_lt_l ((S_even + atan_term q (2 * r)) - (S_next + atan_term q (2 * r + 2)))
                        (atan_term q (2 * r + 1) - atan_term q (2 * r + 2))
                        0 Heq Hp).
Qed.

(* ===== Section 2. Live Coq vm_compute fixed-point engine (scale M = 10^60).
   Label: [Pilot . Reading-level].
   Pure Z integer arithmetic executed directly by Coq's kernel VM: zero
   external oracle values for pi, ln 2, ln(3/2), ln(x0/2^13), ln(x0),
   ln(N3), sigma, tau, or mu. ===== *)

Definition POW10 (k : nat) : Z := (10 ^ Z.of_nat k)%Z.
Definition P55 : positive := (10 ^ 55)%positive.

Definition M60 : Z := POW10 60.

(* 2.1 Exact 55-decimal-place rational bracket for N3 (width 10^-55).
   Verified directly by cubic sign change P(N3_lo) < 0 < P(N3_hi) and
   Theorem cubic_root_strictly_inside. *)
Definition N3_lo_55 : Z := 218516913962195616968020152813624452354876492822597872078647.
Definition N3_hi_55 : Z := 218516913962195616968020152813624452354876492822597872078648.

Lemma pin_N3_cubic_bracket :
  zz_cubic_bracket_face (N3_lo_55 # P55)%Q (N3_hi_55 # P55)%Q.
Proof. vm_compute. exact n46_refl. Qed.

(* Shifted cubic sign-change mirror (same bracket, zero-cancellation form). *)
Lemma pin_N3_shifted_bracket :
  @n46Id bool true
    (andb (n46Qlt_bool (zz_P_shifted ((N3_lo_55 - 21851 * POW10 55) # P55)%Q) 0)
          (n46Qlt_bool 0 (zz_P_shifted ((N3_hi_55 - 21851 * POW10 55) # P55)%Q))).
Proof. vm_compute. exact n46_refl. Qed.

(* 2.2 Exact 55dp bracket for sqrt(3): s3_lo^2 < 3 < s3_hi^2. *)
Definition s3_lo_55 : Z := 17320508075688772935274463415058723669428052538103806280.
Definition s3_hi_55 : Z := 17320508075688772935274463415058723669428052538103806281.

Lemma pin_sqrt3_bracket :
  @n46Id bool true
    (andb (Z.ltb (s3_lo_55 * s3_lo_55) (3 * POW10 110))
          (Z.ltb (3 * POW10 110) (s3_hi_55 * s3_hi_55))).
Proof. vm_compute. exact n46_refl. Qed.

Local Open Scope Z_scope.

(* 2.3 Fixed-point Machin pi = 16*atan(1/5) - 4*atan(1/239) scaled by M60.
   m_terms even (42 for q=5, 14 for q=239) => S_{2r} <= true atan(1/q) < S_{2r+1}. *)
Fixpoint fp_atan_loop (q2 : Z) (k : nat) (m : nat) (t : Z) (acc : Z) : Z :=
  match m with
  | O => acc
  | S m' =>
      let term := Z.div t (Z.of_nat (2 * k + 1)) in
      let acc' := if Nat.even k then acc + term else acc - term in
      fp_atan_loop q2 (S k) m' (Z.div t q2) acc'
  end.

Definition fp_atan_even_bounds (q : Z) (m : nat) : Z * Z :=
  let q2 := q * q in
  let t0 := Z.div M60 q in
  let s_lo := fp_atan_loop q2 0 m t0 0 in
  let qpow := Z.pow q (Z.of_nat (2 * m + 1)) in
  let next_term := Z.div M60 (Z.of_nat (2 * m + 1) * qpow) in
  let err := next_term + Z.of_nat (3 * m + 4) in
  (s_lo, s_lo + err).

Definition pi_fp_bounds : Z * Z :=
  let '(a5_lo, a5_hi) := fp_atan_even_bounds 5 42 in
  let '(a239_lo, a239_hi) := fp_atan_even_bounds 239 14 in
  (16 * a5_lo - 4 * a239_hi, 16 * a5_hi - 4 * a239_lo).

(* 2.4 Fixed-point atanh ln((q+1)/(q-1)) = 2 * sum 1/((2k+1)*q^(2k+1)) scaled by M60. *)
Fixpoint fp_atanh_q_loop (q2 : Z) (k : nat) (m : nat) (t : Z) (acc : Z) : Z :=
  match m with
  | O => acc
  | S m' =>
      let term := Z.div t (Z.of_nat (2 * k + 1)) in
      fp_atanh_q_loop q2 (S k) m' (Z.div t q2) (acc + term)
  end.

Definition fp_ln_ratio_q_bounds (q : Z) (m : nat) : Z * Z :=
  let q2 := q * q in
  let s := 2 * fp_atanh_q_loop q2 0 m (Z.div M60 q) 0 in
  let qpow := Z.pow q (Z.of_nat (2 * m + 1)) in
  let tail_num := 2 * M60 * q2 in
  let tail_den := Z.of_nat (2 * m + 1) * qpow * (q2 - 1) in
  let tail_ub := Z.div (tail_num + tail_den - 1) tail_den + 1 in
  let err := tail_ub + Z.of_nat (6 * m + 2) in
  (s, s + err).

(* Adams 1778 three-term identity: ln 2 = 7 ln(16/15) + 5 ln(25/24) + 3 ln(81/80). *)
Definition ln2_fp_bounds : Z * Z :=
  let '(l1, h1) := fp_ln_ratio_q_bounds 31 20 in
  let '(l2, h2) := fp_ln_ratio_q_bounds 49 17 in
  let '(l3, h3) := fp_ln_ratio_q_bounds 161 13 in
  (7 * l1 + 5 * l2 + 3 * l3, 7 * h1 + 5 * h2 + 3 * h3).

(* ln(3/2) via q = 5: (1 + 1/5)/(1 - 1/5) = 3/2, 42 terms. *)
Definition ln32_fp_bounds : Z * Z := fp_ln_ratio_q_bounds 5 42.

(* 2.5 Fixed-point atanh(num/den) = 2 * sum (num/den)^(2k+1)/(2k+1) scaled by M60
   for 0 < num < den.  Used for ln(3*N3 / 2^16) = ln(x0 / 2^13) with 8 terms
   (ratio ~ 1.45507e-4, shrinks by ~ 2.12e-8 per term). *)
Fixpoint fp_atanh_frac_loop (num2 den2 : Z) (k : nat) (m : nat) (t : Z) (acc : Z) : Z :=
  match m with
  | O => acc
  | S m' =>
      let term := Z.div t (Z.of_nat (2 * k + 1)) in
      fp_atanh_frac_loop num2 den2 (S k) m' (Z.div (t * num2) den2) (acc + term)
  end.

Definition fp_ln_ratio_frac_bounds (num den : Z) (m : nat) : Z * Z :=
  let num2 := num * num in
  let den2 := den * den in
  let s := 2 * fp_atanh_frac_loop num2 den2 0 m (Z.div (M60 * num) den) 0 in
  let tail_num := 2 * M60 * Z.pow num (Z.of_nat (2 * m + 1)) * den2 in
  let tail_den := Z.of_nat (2 * m + 1) * Z.pow den (Z.of_nat (2 * m + 1)) * (den2 - num2) in
  let tail_ub := Z.div (tail_num + tail_den - 1) tail_den + 1 in
  let err := tail_ub + Z.of_nat (6 * m + 2) in
  (s, s + err).

(* Full end-to-end mu enclosure evaluator parameterized by N3_lo/N3_hi at scale 10^55. *)
Definition eval_mu_from_N3_55 (n3_lo n3_hi : Z) : Z * Z :=
  let '(ln2_lo, ln2_hi) := ln2_fp_bounds in
  let '(ln32_lo, ln32_hi) := ln32_fp_bounds in
  let '(pi_lo, pi_hi) := pi_fp_bounds in
  let s3_lo := s3_lo_55 * POW10 5 in
  let s3_hi := s3_hi_55 * POW10 5 in
  let pis3_lo := Z.div (pi_lo * M60) s3_hi in
  let pis3_hi := Z.div (pi_hi * M60) s3_lo + 1 in
  let D16_exact := (65536 * POW10 55)%Z in
  let '(r_lo, _) := fp_ln_ratio_frac_bounds (3 * n3_lo - D16_exact) (3 * n3_lo + D16_exact) 8 in
  let '(_, r_hi_raw) := fp_ln_ratio_frac_bounds (3 * n3_hi - D16_exact) (3 * n3_hi + D16_exact) 8 in
  let lnx0_lo := 13 * ln2_lo + r_lo in
  let lnx0_hi := 13 * ln2_hi + r_hi_raw in
  let ln3_lo := ln2_lo + ln32_lo in
  let ln3_hi := ln2_hi + ln32_hi in
  let lnN3_lo := 16 * ln2_lo - ln3_hi + r_lo in
  let lnN3_hi := 16 * ln2_hi - ln3_lo + r_hi_raw in
  let den_lo := lnN3_lo - 8 * M60 + pis3_lo in
  let den_hi := lnN3_hi - 8 * M60 + pis3_hi in
  let mu_lo := Z.div (3 * lnx0_lo * M60) den_hi in
  let mu_hi := Z.div (3 * lnx0_hi * M60) den_lo + 1 in
  (mu_lo, mu_hi).

Definition mu_fp_lo : Z := fst (eval_mu_from_N3_55 N3_lo_55 N3_hi_55).
Definition mu_fp_hi : Z := snd (eval_mu_from_N3_55 N3_lo_55 N3_hi_55).

(* Also compute sigma and tau enclosures scaled by M60. *)
Definition sigma_fp_bounds : Z * Z :=
  let '(ln2_lo, ln2_hi) := ln2_fp_bounds in
  let '(ln32_lo, ln32_hi) := ln32_fp_bounds in
  let '(pi_lo, pi_hi) := pi_fp_bounds in
  let s3_lo := s3_lo_55 * POW10 5 in
  let s3_hi := s3_hi_55 * POW10 5 in
  let pis3_lo := Z.div (pi_lo * M60) s3_hi in
  let pis3_hi := Z.div (pi_hi * M60) s3_lo + 1 in
  let D16_exact := (65536 * POW10 55)%Z in
  let '(r_lo, _) := fp_ln_ratio_frac_bounds (3 * N3_lo_55 - D16_exact) (3 * N3_lo_55 + D16_exact) 8 in
  let '(_, r_hi_raw) := fp_ln_ratio_frac_bounds (3 * N3_hi_55 - D16_exact) (3 * N3_hi_55 + D16_exact) 8 in
  let lnx0_lo := 13 * ln2_lo + r_lo in
  let lnx0_hi := 13 * ln2_hi + r_hi_raw in
  let ln3_lo := ln2_lo + ln32_lo in
  let ln3_hi := ln2_hi + ln32_hi in
  let lnN3_lo := 16 * ln2_lo - ln3_hi + r_lo in
  let lnN3_hi := 16 * ln2_hi - ln3_lo + r_hi_raw in
  let num_lo := 3 * lnx0_lo - lnN3_hi + 8 * M60 - pis3_hi in
  let num_hi := 3 * lnx0_hi - lnN3_lo + 8 * M60 - pis3_lo in
  (Z.div num_lo 2 - 1, Z.div num_hi 2 + 2).

Definition tau_fp_bounds : Z * Z :=
  let '(ln2_lo, ln2_hi) := ln2_fp_bounds in
  let '(ln32_lo, ln32_hi) := ln32_fp_bounds in
  let '(pi_lo, pi_hi) := pi_fp_bounds in
  let s3_lo := s3_lo_55 * POW10 5 in
  let s3_hi := s3_hi_55 * POW10 5 in
  let pis3_lo := Z.div (pi_lo * M60) s3_hi in
  let pis3_hi := Z.div (pi_hi * M60) s3_lo + 1 in
  let D16_exact := (65536 * POW10 55)%Z in
  let '(r_lo, _) := fp_ln_ratio_frac_bounds (3 * N3_lo_55 - D16_exact) (3 * N3_lo_55 + D16_exact) 8 in
  let '(_, r_hi_raw) := fp_ln_ratio_frac_bounds (3 * N3_hi_55 - D16_exact) (3 * N3_hi_55 + D16_exact) 8 in
  let ln3_lo := ln2_lo + ln32_lo in
  let ln3_hi := ln2_hi + ln32_hi in
  let lnN3_lo := 16 * ln2_lo - ln3_hi + r_lo in
  let lnN3_hi := 16 * ln2_hi - ln3_lo + r_hi_raw in
  let den_lo := lnN3_lo - 8 * M60 + pis3_lo in
  let den_hi := lnN3_hi - 8 * M60 + pis3_hi in
  (Z.div den_lo 2 - 1, Z.div den_hi 2 + 2).

(* Non-vacuity check: Coq-computed enclosure width is strictly < 10^6 * 10^-60 = 10^-54. *)
Lemma pin_mu_fp_tight_width :
  @n46Id bool true
    (andb (Z.ltb mu_fp_lo mu_fp_hi)
          (Z.ltb (mu_fp_hi - mu_fp_lo) 1000000)).
Proof. vm_compute. exact n46_refl. Qed.

(* Cross-check: Coq-computed live enclosure brackets the Python prec=60 direct
   direct prec=60 reading (60-digit decimal value verified in code below). *)
Lemma pin_mu_coq_brackets_python60 :
  @n46Id bool true
    (andb (Z.ltb mu_fp_lo 7103205334137001727505773422810308498524789991787180833781420)
          (Z.ltb 7103205334137001727505773422810308498524789991787180833781420 mu_fp_hi)).
Proof. vm_compute. exact n46_refl. Qed.

(* Cross-check: exact algebraic consistency mu_fp == 1 + sigma/tau on the
   Coq-computed enclosures. *)
Lemma pin_sigma_tau_consistency :
  let '(slo, shi) := sigma_fp_bounds in
  let '(tlo, thi) := tau_fp_bounds in
  let st_lo := M60 + Z.div (slo * M60) thi in
  let st_hi := M60 + Z.div (shi * M60) tlo + 1 in
  @n46Id bool true
    (andb (Z.ltb st_lo mu_fp_hi)
          (Z.ltb mu_fp_lo st_hi)).
Proof. vm_compute. exact n46_refl. Qed.

(* ===== Section 3. Digit-by-digit reconciliation and discrepancy refutation
   battery (vm_compute).  Label: [Pilot . Reading-level]. ===== *)

(* 3.1 Exact 31-digit floor reconciliation against piu_zz_constants.v:87. *)
Definition lit31_piu_zz : Z := 71032053341370017275057734228103.
Definition sig32_piu_zz : Z := 1161389004533104820528984629866735.
Definition tau32_piu_zz : Z := 190291648559998216823282018815429.

Lemma pin_floor31_exact :
  @n46Id bool true
    (andb (Z.eqb (Z.div mu_fp_lo (POW10 29)) lit31_piu_zz)
          (andb (Z.eqb (Z.div mu_fp_hi (POW10 29)) lit31_piu_zz)
                (andb (Z.ltb (lit31_piu_zz * POW10 29) mu_fp_lo)
                      (Z.ltb (mu_fp_hi - lit31_piu_zz * POW10 29) (POW10 29))))).
Proof. vm_compute. exact n46_refl. Qed.

(* Exact 32-digit truncation reconciliation for sigma and tau against
   piu_zz_constants.v:74 and :78. *)
Lemma pin_sigma32_exact :
  let '(slo, shi) := sigma_fp_bounds in
  @n46Id bool true
    (andb (Z.eqb (Z.div slo (POW10 28)) sig32_piu_zz)
          (andb (Z.eqb (Z.div shi (POW10 28)) sig32_piu_zz)
                (andb (Z.ltb (sig32_piu_zz * POW10 28) slo)
                      (Z.ltb (shi - sig32_piu_zz * POW10 28) (POW10 28))))).
Proof. vm_compute. exact n46_refl. Qed.

Lemma pin_tau32_exact :
  let '(tlo, thi) := tau_fp_bounds in
  @n46Id bool true
    (andb (Z.eqb (Z.div tlo (POW10 28)) tau32_piu_zz)
          (andb (Z.eqb (Z.div thi (POW10 28)) tau32_piu_zz)
                (andb (Z.ltb (tau32_piu_zz * POW10 28) tlo)
                      (Z.ltb (thi - tau32_piu_zz * POW10 28) (POW10 28))))).
Proof. vm_compute. exact n46_refl. Qed.

(* 3.2 Exact 46-digit true floor (overturning LIBRE-1 item 2 old verdict)
   and 50-digit margin ladder. *)
Definition true_floor46 : Z := 71032053341370017275057734228103084985247899917.
Definition true_floor50 : Z := 710320533413700172750577342281030849852478999178718.

Lemma pin_floor46_lo : n46ZeqT (Z.div mu_fp_lo (POW10 14)) true_floor46.
Proof. vm_compute. exact n46_refl. Qed.

Lemma pin_floor46_hi : n46ZeqT (Z.div mu_fp_hi (POW10 14)) true_floor46.
Proof. vm_compute. exact n46_refl. Qed.

Lemma pin_floor50_lo : n46ZeqT (Z.div mu_fp_lo (POW10 10)) true_floor50.
Proof. vm_compute. exact n46_refl. Qed.

Lemma pin_floor50_hi : n46ZeqT (Z.div mu_fp_hi (POW10 10)) true_floor50.
Proof. vm_compute. exact n46_refl. Qed.

(* Prefix reconciliation ladder: 12, 15, 19, 25, 32, 35, 40 dp. *)
Lemma pin_ladder_12dp : n46ZeqT (Z.div mu_fp_lo (POW10 48)) 7103205334137.
Proof. vm_compute. exact n46_refl. Qed.

Lemma pin_ladder_15dp : n46ZeqT (Z.div mu_fp_lo (POW10 45)) 7103205334137001.
Proof. vm_compute. exact n46_refl. Qed.

Lemma pin_ladder_19dp : n46ZeqT (Z.div mu_fp_lo (POW10 41)) 71032053341370017275.
Proof. vm_compute. exact n46_refl. Qed.

Lemma pin_ladder_25dp : n46ZeqT (Z.div mu_fp_lo (POW10 35)) 71032053341370017275057734.
Proof. vm_compute. exact n46_refl. Qed.

Lemma pin_ladder_32dp : n46ZeqT (Z.div mu_fp_lo (POW10 28)) 710320533413700172750577342281030.
Proof. vm_compute. exact n46_refl. Qed.

Lemma pin_ladder_35dp : n46ZeqT (Z.div mu_fp_lo (POW10 25)) 710320533413700172750577342281030849.
Proof. vm_compute. exact n46_refl. Qed.

Lemma pin_ladder_40dp : n46ZeqT (Z.div mu_fp_lo (POW10 20)) 71032053341370017275057734228103084985247.
Proof. vm_compute. exact n46_refl. Qed.

Lemma pin_dp32_first_digit_zero :
  n46ZeqT (Z.div mu_fp_lo (POW10 28) - lit31_piu_zz * 10) 0.
Proof. vm_compute. exact n46_refl. Qed.

Lemma pin_dp33_second_digit_eight :
  n46ZeqT (Z.div mu_fp_lo (POW10 27) - lit31_piu_zz * 100) 8.
Proof. vm_compute. exact n46_refl. Qed.

(* 3.3 Formal refutations of all discrepant readings (vm_compute). *)

(* Refutation 1: LIBRE-1 item 2 float64 reading (16dp) overshoots mu_fp_hi. *)
Lemma refute_item2_float64 :
  @n46Id bool true (Z.ltb mu_fp_hi (7103205334137003 * POW10 45)).
Proof. vm_compute. exact n46_refl. Qed.

(* Refutation 2: W5 19-digit reading from 17dp truncated N3 falls strictly
   below mu_fp_lo; live Coq evaluation on W5's exact 17dp N3 reproduces
   the undershoot. *)
Definition w5_mu_fp_hi : Z :=
  snd (eval_mu_from_N3_55 (218516913962195617 * POW10 42)
                          (218516913962195617 * POW10 42 + 1)).

Lemma refute_w5_N3_trunc17 :
  @n46Id bool true
    (andb (Z.ltb w5_mu_fp_hi mu_fp_lo)
          (Z.eqb (Z.div w5_mu_fp_hi (POW10 28))
                  710320533413700172734798873602000)).
Proof. vm_compute. exact n46_refl. Qed.

(* Refutation 3: Zt99Defs.v:34 t46 (N46 witness) overshoots mu_fp_hi at dp32. *)
Lemma refute_zt99_t46 :
  @n46Id bool true
    (Z.ltb mu_fp_hi (71032053341370017275057734228103277434585821130 * POW10 14)).
Proof. vm_compute. exact n46_refl. Qed.

(* Exact origin check: Zt99Defs.v:34 t46 equals floor(10^46 * (n_chk7 / tau_z)). *)
Lemma pin_t46_is_chk7_ratio :
  n46ZeqT (Z.div (202657443708768877 * POW10 46) 28530421714662509)
          71032053341370017275057734228103277434585821130.
Proof. vm_compute. exact n46_refl. Qed.

(* Refutation 4: zt96 stale 33dp band [...227, ...228) lies strictly above mu_fp_hi. *)
Lemma refute_zt96_band33 :
  @n46Id bool true (Z.ltb mu_fp_hi (7103205334137001727505773422810327 * POW10 27)).
Proof. vm_compute. exact n46_refl. Qed.

(* Refutation 5: 1 + piu_zzc_sigma/piu_zzc_tau 46dp truncation expansion overshoots mu_fp_hi. *)
Lemma refute_sig32_tau32_46 :
  @n46Id bool true
    (Z.ltb mu_fp_hi (71032053341370017275057734228103277576615570510 * POW10 14)).
Proof. vm_compute. exact n46_refl. Qed.

(* Reconciliation with LIBRE3:6053 (49dp printout): true mu lies strictly
   between dp49=1 and dp49=2 (confirming 48/48 frac digit match and +1 ulp print round). *)
Lemma pin_libre3_6053_dp49_gap :
  @n46Id bool true
    (andb (Z.ltb (71032053341370017275057734228103084985247899917871 * POW10 11) mu_fp_lo)
          (Z.ltb mu_fp_hi (71032053341370017275057734228103084985247899917872 * POW10 11))).
Proof. vm_compute. exact n46_refl. Qed.

(* 3.4 Negative controls (non-vacuity of the 46-digit window and cubic bracket). *)
Lemma ctrl_floor46_strict_lo :
  @n46Id bool true (Z.ltb (true_floor46 * POW10 14) mu_fp_lo).
Proof. vm_compute. exact n46_refl. Qed.

Lemma ctrl_floor46_strict_hi :
  @n46Id bool true (Z.ltb mu_fp_hi ((true_floor46 + 1) * POW10 14)).
Proof. vm_compute. exact n46_refl. Qed.

Lemma ctrl_cubic_lo_outside :
  n46QltT (zz_P ((N3_lo_55 - POW10 5) # P55)%Q) 0.
Proof. vm_compute. exact n46_refl. Qed.

Lemma ctrl_cubic_hi_outside :
  n46QltT 0 (zz_P ((N3_hi_55 + POW10 5) # P55)%Q).
Proof. vm_compute. exact n46_refl. Qed.

(* ===== Section 4. Closing assumption audit. ===== *)

Print Assumptions n46_Qsub_nonneg.
Print Assumptions n46_Qpos_sub.
Print Assumptions n46_Qle_of_sub_nonneg.
Print Assumptions n46_Qlt_of_pos_sub.
Print Assumptions n46_Qnonneg_plus.
Print Assumptions n46_Qnonneg_plus_const.
Print Assumptions n46_Qmorph_P.
Print Assumptions n46_Qeq_lt_r.
Print Assumptions n46_Qlt_eq_l.
Print Assumptions n46_Qeq_lt_l.
Print Assumptions n46_Qlt_eq_r.
Print Assumptions zz_P_eq_oeis_scaled.
Print Assumptions zz_P_shifted_eq.
Print Assumptions zz_P_step_factor_pos.
Print Assumptions zz_P_strict_step.
Print Assumptions cubic_root_strictly_inside.
Print Assumptions closed_form_eq_sigma_tau.
Print Assumptions Qinv_pos_of_pos.
Print Assumptions Qdiv_le_mono_l_pos.
Print Assumptions Qdiv_le_mono_r_pos.
Print Assumptions mu_closed_iv_sound.
Print Assumptions sqrt_bracket_strict.
Print Assumptions Zpower_pos_q.
Print Assumptions n46_Qmult_neq0.
Print Assumptions Qinv_mult_pos.
Print Assumptions atanh_tail_contraction.
Print Assumptions atan_term_strict_dec.
Print Assumptions atan_nested_step.
Print Assumptions pin_N3_cubic_bracket.
Print Assumptions pin_N3_shifted_bracket.
Print Assumptions pin_sqrt3_bracket.
Print Assumptions pin_mu_fp_tight_width.
Print Assumptions pin_mu_coq_brackets_python60.
Print Assumptions pin_sigma_tau_consistency.
Print Assumptions pin_floor31_exact.
Print Assumptions pin_sigma32_exact.
Print Assumptions pin_tau32_exact.
Print Assumptions pin_floor46_lo.
Print Assumptions pin_floor46_hi.
Print Assumptions pin_floor50_lo.
Print Assumptions pin_floor50_hi.
Print Assumptions pin_ladder_12dp.
Print Assumptions pin_ladder_15dp.
Print Assumptions pin_ladder_19dp.
Print Assumptions pin_ladder_25dp.
Print Assumptions pin_ladder_32dp.
Print Assumptions pin_ladder_35dp.
Print Assumptions pin_ladder_40dp.
Print Assumptions pin_dp32_first_digit_zero.
Print Assumptions pin_dp33_second_digit_eight.
Print Assumptions refute_item2_float64.
Print Assumptions refute_w5_N3_trunc17.
Print Assumptions refute_zt99_t46.
Print Assumptions pin_t46_is_chk7_ratio.
Print Assumptions refute_zt96_band33.
Print Assumptions refute_sig32_tau32_46.
Print Assumptions pin_libre3_6053_dp49_gap.
Print Assumptions ctrl_floor46_strict_lo.
Print Assumptions ctrl_floor46_strict_hi.
Print Assumptions ctrl_cubic_lo_outside.
Print Assumptions ctrl_cubic_hi_outside.
