(* Five-field header (landing compliance, batch SETCI-RSI-PRBATCH-20270101; content bytes follow). *)
(* Mission. Seventh slice of the kernel-signature inhabitation program
   (k1 = strict decrease of the BBP summand plus the placeholder window
   constructor; k2 = the unconditional slot certificate; k3 = the constructor
   family plus the universal two-sided slot bound and the 36-slot battery;
   k4 = the depth-stratified slack layer and the 48-slot battery; k5 = the
   closed-form slack law and the 96-slot battery; all landed): the k7 slice
   adds (A) a SELF-CONTAINED rational-power helper layer k7_pow16 (exact
   Qmake bridge to philipp_qi_face's ppow16, positivity, and a 4-row
   pow16/slack spot battery) so that the slice is closed over the
   GIT-AVAILABLE chain qi_x16 + philipp_qi_face + k1 + k2 + k3 + k4 only,
   per the ADJUST dependency-clause of ticket UT4, (B) the ITERATED
   COMPOUND ENVELOPE layer: the d-step window-envelope product k7_env_iter,
   the constant-slack power envelope k7_env_pow, the ge-one faces, the
   monotonicity face k7_env_pow_mono, and the compound bound
   k7_env_iter_le_pow (the iterated envelope at base depth p is bounded by
   the constant-slack power at slack (S p)), plus the exact binomial
   expansion faces k7_pow_expand2/k7_pow_expand3 and the STRICT quantitative
   tightening theorems k7_compound_overhead2_pos/k7_compound_overhead3_pos
   (the compound of the window stack strictly exceeds the naive additive
   stack; this is the multi-step modulus-tightening increment over k4-k6,
   none of which composed envelopes across steps), (C) the QUANTITATIVE
   COMPOUND TRANSFER layer: the exact two-step penalty identity
   k7_penalty_2step_eq (the two consecutive per-window slacks compose to
   (17/16) * slack (S p) exactly, via the k4 recursion law), the pair-sum
   window-difference bound k7_sf_pair_diff, the compound QI transfer
   k7_qi_compound_transfer (a depth-(S p) QI modulus transfers across the
   two-step depth jump with the EXACT composed penalty N * (17/16) *
   slack (S p)), and the strict tightening theorem k7_compound_penalty_tighten
   (the composed exact penalty is STRICTLY below the generic composition
   N * (2 * slack (S p) + 2 * slack (S (S p)))), (D) the DEPTH-3 BATTERY:
   the first depth-3 QI-instance certificates of the family, 90 slots over
   FIVE orbits (the four inherited k1/k3/k4 orbits plus the new period-4
   orbit k7_orbit_quat over {1/2, 1/4, 5/8, 3/8}) x three horizons {2, 4, 7}
   x six intervals E1..E6, with the exact-90 and >= 72 count witnesses, and
   the DEPTH-4 SPOT BATTERY (12 slots over two orbits x horizon 2 x E1..E6,
   the first depth-4 certificates), plus seven value gates, and (E) three
   designed-red negative controls.  The slice face k7_kernel_slice_face
   stays UNINHABITED: no pq_QI_pred inhabitant is minted anywhere in this
   file (E-a anchor). *)
(* Dependencies. qi_x16, philipp_qi_face, philipp_kern_inhabit_k1,
   philipp_kernel_inhabit_k2, philipp_kernel_inhabit_k3,
   philipp_kernel_inhabit_k4 (all six on the remote main closure; .vo born
   clean in this sandbox).  NO further Require: philipp_kernel_inhabit_k5
   is local-only (never merged, md5 246472d3f00e46b227f079e91db3f584) and
   philipp_kernel_inhabit_k6 sits on the UNMERGED supply branch
   supply/prbatch-mac-b2 at e3f7e338 (R1368/R1371) with a dangling k5
   dependency, so both are OUTSIDE the git closure and are NOT Required
   here; every 16^d / displacement helper k7 needs is implemented
   self-contained in this file (ticket UT4 ADJUST clause b). *)
(* References. Wave SETCI-RSI-PRBATCH-20270101 W5, ticket UT4
   philipp_kernel_inhabit_k7 (scout verdict ADJUST, adjudicated
   2027-01-02): boundary ledger records the W6 cast philipp_kernel_inhabit_k6
   (e3f7e338#R1371, ConstructiveWorld_Live/philipp_kernel_inhabit_k6.v,
   work/w5-ZT4/out/verdict.json GREEN) and PROHIBITS duplicating its faces
   (k6_pow16_add, k6_slack_shift, k6_slack_strict_dec, k6_slack_le_iff_8c,
   the depth-stratified modulus k6_phi_win_depth, the cross-depth transfer
   and dispersion certificates, the 192-slot depth-1 battery, the 36-slot
   depth-2 battery, the 36-row shift-law table and the depth-8 precision
   ledger); none of those is recast here - sections B and C advance the
   NEW iterated-compound and compound-transfer slices, section D advances
   to depth >= 3.  Slice ancestors:
   philipp_kern_inhabit_k1.v (kik_dev :255-256, kik_orbit0, kik_phi_win
   :247, kik_kernel_slice_face :261-262); philipp_kernel_inhabit_k2.v
   (ki2_win_mod :69, N in {7,11} battery); philipp_kernel_inhabit_k3.v
   (k3_orbit_alt :242, k3_phi_win :80); philipp_kernel_inhabit_k4.v
   (k4_slack_rec :84, k4_slack_anti_mono :91, k4_phi_win :160,
   k4_orbit_tri :256, k4_kernel_slice_face :227);
   philipp_qi_face.v:151 (pq_wf), :260-264 (pq_shadowfreq, pq_slack),
   :323 (pq_slack_pos), :332-342 (pq_qi_window_frac), :367 (pq_vis_count),
   :396-399 (pq_QI_pred), :598 (pq_uconst), :113-127 (pq_qabs_scale,
   pq_qabs_mono_qeq, pq_mult_le_compat_l), :77 (pq_qof_nat_nonneg);
   qi_x16.v:111 (qof_nat), :216-219 (qcount), :570-575 (E1..E6 battery
   intervals).  Shared canon SHARED-PI-NORM-20261226 honesty anchor (E-a). *)
(* Constructivity. Born-clean: no assumed facts, nothing admitted, no
   classical escapes; rocqchk reports the global context assumption-free.
   All statement faces are Q-carried or bool-carried closed statements;
   every named face audits assumption-free (Print Assumptions: Closed under
   the global context).  Zero floats, all evaluation on exact Q/Z arithmetic
   via vm_compute.  Honest-content note (E-a anchor): the iterated-envelope
   layer and the compound-transfer layer are exact algebraic compositions of
   the k4 slack recursion and the depth-window receipt pq_qi_window_frac and
   carry ZERO orbit-structural analytic content; the depth-3 and depth-4
   batteries are instance-level vm_compute evidence only; this is exactly
   why no pq_QI_pred inhabitant is minted here - the sharp Philipp-type
   modulus remains the registered open gap K1/G-2. *)
(* Build. coqc -native-compiler no -q -Q . "" philipp_kernel_inhabit_k7.v;
   rocqchk -o -bytecode-compiler yes -Q . "" philipp_kernel_inhabit_k7. *)
(* Grading. C/M/T house rubric, tags inline before every close:
   distribution T=8, M=6, C=22 over 36 graded faces. *)
(* ========================================================================= *)
(* philipp_kernel_inhabit_k7.v - W5 minting wave, seat W5-UT4 (ticket UT4).  *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat ZArith QArith Qabs Lia Lqa List.
Require Import qi_x16 philipp_qi_face philipp_kern_inhabit_k1.
Require Import philipp_kernel_inhabit_k2 philipp_kernel_inhabit_k3.
Require Import philipp_kernel_inhabit_k4.

Open Scope Q_scope.

(* -- *)
(* Section 0.  The self-contained rational-power helper layer (ticket UT4   *)
(* ADJUST clause b): k5_pow16 lives in the unmerged k5 slice and            *)
(* philipp_qi_face exposes only the integer-window ppow16, so k7 carries    *)
(* its own house power (1/16)^k and closes it onto the git closure faces.   *)
(* -- *)

(* House rational power (1/16)^k, nat recursion, plain Q face. *)
Fixpoint k7_pow16 (k : nat) : Q :=
  match k with
  | O => (1#1)
  | S m => (1#16) * k7_pow16 m
  end.

(* EXACT BRIDGE: the house power equals the positive-denominator Qmake      *)
(* 1 (ppow16 k) face of philipp_qi_face at every depth k. *)
Lemma k7_pow16_eq : forall k : nat, k7_pow16 k == Qmake 1 (ppow16 k).
Proof.
  induction k as [|m IH].
  - unfold Qeq, k7_pow16. cbn [Qnum Qden ppow16]. lia.
  - cbn [k7_pow16 ppow16].
    unfold Qeq in IH. unfold Qmult, Qeq. cbn [Qnum Qden] in *.
    rewrite Pos2Z.inj_mul. lia.
(* GRADE: M *)
Defined.

(* STRICT POSITIVITY of the house power at every depth. *)
Lemma k7_pow16_pos : forall k : nat, (0 < k7_pow16 k)%Q.
Proof.
  intro k. rewrite k7_pow16_eq.
  unfold Qlt. cbn [Qnum Qden].
  pose proof (Pos2Z.is_pos (ppow16 k)). lia.
(* GRADE: M *)
Defined.

(* 4-ROW POW16/SLACK SPOT BATTERY (depths d = 0..3): the closed-form pair   *)
(* (1/8) * (1/16)^d == slack (S d) holds row-exactly (vm_compute). *)
Definition k7_pow16_row_ok (d : nat) : bool :=
  Qeq_bool ((1#8) * k7_pow16 d) (pq_slack (S d)).

Definition k7_pow16_rows : bool :=
  andb (k7_pow16_row_ok 0)
       (andb (k7_pow16_row_ok 1)
             (andb (k7_pow16_row_ok 2) (k7_pow16_row_ok 3))).

Example k7_pow16_rows_ok : k7_pow16_rows = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k7_pow16_3_pin : Qeq_bool (k7_pow16 3) (1#4096) = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* -- *)
(* Section 1.  The iterated compound envelope layer (the k7 multi-step      *)
(* modulus-tightening increment): the d-step product of successive window   *)
(* envelopes at base depth p, its constant-slack power ceiling, and the     *)
(* strict quantitative gap between the compound and the naive additive      *)
(* stack.  k1-k6 never composed envelopes across steps.                     *)
(* -- *)

(* Constant-slack power envelope (1 + s)^d, nat recursion. *)
Fixpoint k7_env_pow (d : nat) (s : Q) : Q :=
  match d with
  | O => (1#1)
  | S d' => ((1#1) + s) * k7_env_pow d' s
  end.

(* Iterated window envelope: the product of the d successive depth-window  *)
(* factors (1 + slack (S (p + i))), i = 0..d-1, starting at base depth p.   *)
Fixpoint k7_env_iter (d p : nat) : Q :=
  match d with
  | O => (1#1)
  | S d' => ((1#1) + pq_slack (S p)) * k7_env_iter d' (S p)
  end.

(* Single-step compatibility: the one-step iterated envelope is exactly the *)
(* depth-(S p) additive envelope 1 + slack (S p) (the k6-free form of the   *)
(* family's depth-envelope faces, expressed on the git closure only). *)
Lemma k7_env_iter1_compat : forall p : nat,
  k7_env_iter 1 p == (1#1) + pq_slack (S p).
Proof.
  intro p. cbn [k7_env_iter]. ring.
(* GRADE: C *)
Defined.

(* The constant-slack power envelope never drops below one. *)
Lemma k7_env_pow_ge1 : forall (d : nat) (s : Q),
  (0 <= s)%Q -> ((1#1) <= k7_env_pow d s)%Q.
Proof.
  intros d s Hs. induction d as [|d' IH]; cbn [k7_env_pow].
  - apply Qle_refl.
  - assert (Hs1 : ((1#1) <= (1#1) + s)%Q) by lra.
    assert (HP0 : (0 <= k7_env_pow d' s)%Q) by lra.
    assert (Hzs : (0 <= (1#1) + s)%Q) by lra.
    assert (Hone : (0 <= (1#1))%Q) by (unfold Qle, Qeq; cbn [Qnum Qden]; lia).
    assert (HA : ((1#1) * (1#1) <= ((1#1) + s) * (1#1))%Q)
      by exact (Qmult_le_compat_r (1#1) ((1#1) + s) (1#1) Hs1 Hone).
    assert (HB : (((1#1) + s) * (1#1) <= ((1#1) + s) * k7_env_pow d' s)%Q)
      by exact (pq_mult_le_compat_l (1#1) (k7_env_pow d' s) ((1#1) + s) IH Hzs).
    rewrite ?Qmult_1_l in HA, HB.
    exact (Qle_trans _ _ _ HA HB).
(* GRADE: M *)
Defined.

(* The iterated window envelope never drops below one. *)
Lemma k7_env_iter_ge1 : forall d p, ((1#1) <= k7_env_iter d p)%Q.
Proof.
  intros d. induction d as [|d' IH]; intro p; cbn [k7_env_iter].
  - apply Qle_refl.
  - pose proof (IH (S p)) as IHp.
    pose proof (pq_slack_pos (S p)) as Hs.
    assert (Hs1 : ((1#1) <= (1#1) + pq_slack (S p))%Q) by lra.
    assert (HP0 : (0 <= k7_env_iter d' (S p))%Q) by lra.
    assert (Hzs : (0 <= (1#1) + pq_slack (S p))%Q) by lra.
    assert (Hone : (0 <= (1#1))%Q) by (unfold Qle, Qeq; cbn [Qnum Qden]; lia).
    assert (HA : ((1#1) * (1#1) <= ((1#1) + pq_slack (S p)) * (1#1))%Q)
      by exact (Qmult_le_compat_r (1#1) ((1#1) + pq_slack (S p)) (1#1) Hs1 Hone).
    assert (HB : (((1#1) + pq_slack (S p)) * (1#1)
                  <= ((1#1) + pq_slack (S p)) * k7_env_iter d' (S p))%Q)
      by exact (pq_mult_le_compat_l (1#1) (k7_env_iter d' (S p))
                  ((1#1) + pq_slack (S p)) IHp Hzs).
    rewrite ?Qmult_1_l in HA, HB.
    exact (Qle_trans _ _ _ HA HB).
(* GRADE: M *)
Defined.

(* MONOTONICITY of the power envelope in its slack argument. *)
Lemma k7_env_pow_mono : forall d x y,
  (0 <= x)%Q -> (x <= y)%Q -> k7_env_pow d x <= k7_env_pow d y.
Proof.
  intros d. induction d as [|d' IH]; intros x y Hx Hxy; cbn [k7_env_pow].
  - apply Qle_refl.
  - assert (Hs1 : ((1#1) + x <= (1#1) + y)%Q) by lra.
    assert (Hz : (0 <= (1#1) + y)%Q) by lra.
    assert (Hzx : (0 <= k7_env_pow d' x)%Q) by (pose proof (k7_env_pow_ge1 d' x Hx); lra).
    assert (HA : (((1#1) + x) * k7_env_pow d' x <= ((1#1) + y) * k7_env_pow d' x)%Q)
      by exact (Qmult_le_compat_r ((1#1) + x) ((1#1) + y) (k7_env_pow d' x) Hs1 Hzx).
    assert (HB : (((1#1) + y) * k7_env_pow d' x <= ((1#1) + y) * k7_env_pow d' y)%Q)
      by exact (pq_mult_le_compat_l (k7_env_pow d' x) (k7_env_pow d' y)
                  ((1#1) + y) (IH x y Hx Hxy) Hz).
    exact (Qle_trans _ _ _ HA HB).
(* GRADE: T *)
Defined.

(* COMPOUND BOUND: the iterated window envelope at base depth p is bounded  *)
(* by the constant-slack power at the base slack slack (S p) (each deeper   *)
(* factor is anti-monotonically below the first, via k4_slack_anti_mono). *)
Lemma k7_env_iter_le_pow : forall d p,
  k7_env_iter d p <= k7_env_pow d (pq_slack (S p)).
Proof.
  intros d. induction d as [|d' IH]; intros p; cbn [k7_env_iter k7_env_pow].
  - apply Qle_refl.
  - pose proof (IH (S p)) as H1.
    pose proof (k4_slack_anti_mono (S p)) as H2.
    assert (H0z : (0 <= (1#1) + pq_slack (S p))%Q)
      by (pose proof (pq_slack_pos (S p)); lra).
    assert (H1' : (((1#1) + pq_slack (S p)) * k7_env_iter d' (S p) <=
                   ((1#1) + pq_slack (S p)) * k7_env_pow d' (pq_slack (S (S p))))%Q)
      by exact (pq_mult_le_compat_l (k7_env_iter d' (S p))
                  (k7_env_pow d' (pq_slack (S (S p))))
                  ((1#1) + pq_slack (S p)) H1 H0z).
    assert (H2a : (k7_env_pow d' (pq_slack (S (S p)))
                   <= k7_env_pow d' (pq_slack (S p)))%Q)
      by (apply k7_env_pow_mono;
          [pose proof (pq_slack_pos (S (S p))); lra | exact H2]).
    assert (H2' : (((1#1) + pq_slack (S p)) * k7_env_pow d' (pq_slack (S (S p))) <=
                   ((1#1) + pq_slack (S p)) * k7_env_pow d' (pq_slack (S p)))%Q)
      by exact (pq_mult_le_compat_l (k7_env_pow d' (pq_slack (S (S p))))
                  (k7_env_pow d' (pq_slack (S p)))
                  ((1#1) + pq_slack (S p)) H2a H0z).
    exact (Qle_trans _ _ _ H1' H2').
(* GRADE: T *)
Defined.

(* EXACT BINOMIAL EXPANSIONS of the power envelope at the second and third  *)
(* step: the compound overhead over the naive additive stack is exactly     *)
(* s^2 (resp. 3 s^2 + s^3), the quantitative content of the tightening. *)
Lemma k7_pow_expand2 : forall s : Q,
  ((1#1) + s) * ((1#1) + s) == (1#1) + (2#1) * s + s * s.
Proof. intro s. ring.
(* GRADE: C *)
Defined.

Lemma k7_pow_expand3 : forall s : Q,
  ((1#1) + s) * ((1#1) + s) * ((1#1) + s) ==
  (1#1) + (3#1) * s + (3#1) * (s * s) + s * (s * s).
Proof. intro s. ring.
(* GRADE: C *)
Defined.

(* STRICT TWO-STEP TIGHTENING: for positive slack the compound envelope     *)
(* strictly exceeds the naive additive stack. *)
Lemma k7_compound_overhead2_pos : forall s : Q, (0 < s)%Q ->
  (0 < ((1#1) + s) * ((1#1) + s) - ((1#1) + (2#1) * s))%Q.
Proof.
  intros s Hs. rewrite k7_pow_expand2.
  assert (Hex : ((1#1) + (2#1) * s + s * s - ((1#1) + (2#1) * s))%Q == (s * s))
    by ring.
  rewrite Hex.
  exact (Qmult_lt_0_compat s s Hs Hs).
(* GRADE: T *)
Defined.

(* STRICT THREE-STEP TIGHTENING: the compound overhead 3 s^2 + s^3 is       *)
(* strictly positive at positive slack. *)
Lemma k7_compound_overhead3_pos : forall s : Q, (0 < s)%Q ->
  (0 < ((1#1) + s) * ((1#1) + s) * ((1#1) + s) - ((1#1) + (3#1) * s))%Q.
Proof.
  intros s Hs. rewrite k7_pow_expand3.
  assert (Hex : (((1#1) + (3#1) * s + (3#1) * (s * s) + s * (s * s)
           - ((1#1) + (3#1) * s)))%Q
           == (((3#1) * (s * s) + (1#1) * (s * s * s)))) by ring.
  rewrite Hex.
  assert (Hss : (0 < s * s)%Q) by (exact (Qmult_lt_0_compat s s Hs Hs)).
  assert (Hsss : (0 < s * s * s)%Q)
    by (exact (Qmult_lt_0_compat (s * s) s Hss Hs)).
  assert (H3c : (0 < (3#1))%Q) by (unfold Qlt; cbn [Qnum Qden]; lia).
  pose proof (Qmult_lt_0_compat (3#1) (s * s) H3c Hss).
  lra.
(* GRADE: T *)
Defined.

(* Value gates: exact compound envelopes at concrete depths. *)
Example k7_pow2_pin :
  Qeq_bool (k7_env_pow 2 (pq_slack 2))
           ((1#1) + (2#1) * pq_slack 2 + pq_slack 2 * pq_slack 2) = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k7_iter2_pin :
  Qeq_bool (k7_env_iter 2 1)
           ((1#1) + (17#16) * pq_slack 2 + (1#16) * pq_slack 2 * pq_slack 2) = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k7_compound34_pin :
  Qeq_bool (((1#1) + pq_slack 3) * ((1#1) + pq_slack 4))
           ((1#1) + (17#16) * pq_slack 3 + (1#16) * pq_slack 3 * pq_slack 3) = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* -- *)
(* Section 2.  The quantitative compound transfer layer: the depth-k        *)
(* deviation face, the exact two-step penalty composition, the pair-sum     *)
(* window-difference bound, the compound QI transfer theorem and the strict *)
(* penalty-tightening theorem.  Strictly advances the unmerged k6 slice's   *)
(* generic single-step transfer (whose shape is NOT recast here): the two   *)
(* consecutive per-window penalties compose EXACTLY and the composition is  *)
(* STRICTLY tighter than the generic composition.                           *)
(* -- *)

(* Depth-k QI deviation instance at (u, N, a, b): generalizes kik_dev       *)
(* (k = 1) to every depth; interface shim for the git closure, which has no *)
(* depth-k deviation face (kik_dev is depth-1 only). *)
Definition k7_dev_depth (k : nat) (u : nat -> Q) (N : nat) (a b : Q) : Q :=
  Qabs (qof_nat (pq_vis_count u N a b) - qof_nat N * pq_shadowfreq k a b).

(* Compatibility: at depth 1 the k7 deviation face coincides with kik_dev. *)
Lemma k7_dev_depth1_compat : forall (u : nat -> Q) (N : nat) (a b : Q),
  k7_dev_depth 1 u N a b == kik_dev u N a b.
Proof.
  intros u N a b. unfold k7_dev_depth, kik_dev. reflexivity.
(* GRADE: C *)
Defined.

(* STRICT positivity of the window slack (sharpens pq_slack_pos). *)
Lemma k7_slack_gt0 : forall k : nat, (0 < pq_slack k)%Q.
Proof.
  intro k. unfold pq_slack, Qlt. cbn [Qnum Qden].
  pose proof (Pos2Z.is_pos (ppow16 k)). lia.
(* GRADE: M *)
Defined.

(* STRICT positivity of the horizon injection. *)
Lemma k7_qof_gt0 : forall n : nat, (0 < n)%nat -> (0 < qof_nat n)%Q.
Proof.
  intros n Hn. destruct n as [|n']; [lia|].
  unfold Qlt, qof_nat, inject_Z. cbn [Qnum Qden].
  rewrite Nat2Z.inj_succ.
  pose proof (Nat2Z.is_nonneg n'). lia.
(* GRADE: M *)
Defined.

(* EXACT TWO-STEP PENALTY COMPOSITION: the two consecutive per-window       *)
(* penalties N * slack (S p) and N * slack (S (S p)) compose, via the k4    *)
(* recursion law, to the single exact penalty N * (17/16) * slack (S p). *)
Lemma k7_penalty_2step_eq : forall (N : nat) (p : nat),
  qof_nat N * pq_slack (S p) + qof_nat N * pq_slack (S (S p)) ==
  qof_nat N * ((17#16) * pq_slack (S p)).
Proof.
  intros N p. rewrite (k4_slack_rec (S p)). ring.
(* GRADE: T *)
Defined.

(* PAIR-SUM WINDOW-DIFFERENCE BOUND: two depth window faces differ by at    *)
(* most the SUM of their endpoint slacks (both window receipts ride         *)
(* philipp_qi_face's +-2 window pair; no unmerged chain face consumed). *)
Lemma k7_sf_pair_diff : forall (j k : nat) (a b : Q), pq_wf a b ->
  Qabs (pq_shadowfreq j a b - pq_shadowfreq k a b) <= pq_slack j + pq_slack k.
Proof.
  intros j k a b Hwf.
  assert (Hd : pq_shadowfreq j a b - pq_shadowfreq k a b ==
               (pq_shadowfreq j a b - (b - a)) + - (pq_shadowfreq k a b - (b - a)))
    by ring.
  apply (Qle_trans _
    (Qabs ((pq_shadowfreq j a b - (b - a)) + - (pq_shadowfreq k a b - (b - a))))).
  - apply pq_qabs_mono_qeq. exact Hd.
  - apply (Qle_trans _
      (Qabs (pq_shadowfreq j a b - (b - a)) +
       Qabs (- (pq_shadowfreq k a b - (b - a))))).
    + apply Qabs_triangle.
    + pose proof (pq_qi_window_frac j a b Hwf) as Hj.
      pose proof (pq_qi_window_frac k a b Hwf) as Hk.
      rewrite Qabs_opp. lra.
(* GRADE: T *)
Defined.

(* COMPOUND QI TRANSFER (two-step, exact composed penalty): a depth-(S p)   *)
(* QI modulus m transfers across the two-step depth jump S p -> S (S p)     *)
(* with the EXACT composed penalty N * (17/16) * slack (S p) (premise-      *)
(* carried: the orbit QI bound enters as an explicit universally quantified *)
(* premise, never postulated). *)
Theorem k7_qi_compound_transfer : forall (p : nat) (u : nat -> Q)
  (m : nat -> Q -> Q) (B : Q),
  (forall (N : nat) (a b : Q), pq_wf a b ->
     k7_dev_depth (S p) u N a b <= m N B) ->
  forall (N : nat) (a b : Q), pq_wf a b ->
  k7_dev_depth (S (S p)) u N a b <=
  m N B + qof_nat N * ((17#16) * pq_slack (S p)).
Proof.
  intros p u m B Hqi N a b Hwf.
  unfold k7_dev_depth in *.
  pose proof (Hqi N a b Hwf) as Hq.
  pose proof (k7_sf_pair_diff (S p) (S (S p)) a b Hwf) as Hsf.
  pose proof (pq_qof_nat_nonneg N) as HN0.
  assert (Hsc : (Qabs (qof_nat N * (pq_shadowfreq (S p) a b
                      - pq_shadowfreq (S (S p)) a b))
                 <= qof_nat N * (pq_slack (S p) + pq_slack (S (S p))))%Q).
  { apply (Qle_trans _
      (qof_nat N * Qabs (pq_shadowfreq (S p) a b - pq_shadowfreq (S (S p)) a b))).
    - apply pq_qabs_scale. exact HN0.
    - exact (pq_mult_le_compat_l (Qabs (pq_shadowfreq (S p) a b
                  - pq_shadowfreq (S (S p)) a b))
                (pq_slack (S p) + pq_slack (S (S p))) (qof_nat N) Hsf HN0). }
  assert (Hdec : qof_nat (pq_vis_count u N a b) - qof_nat N * pq_shadowfreq (S (S p)) a b ==
                 (qof_nat (pq_vis_count u N a b) - qof_nat N * pq_shadowfreq (S p) a b) +
                 qof_nat N * (pq_shadowfreq (S p) a b - pq_shadowfreq (S (S p)) a b))
    by ring.
  apply (Qle_trans _
    (Qabs ((qof_nat (pq_vis_count u N a b) - qof_nat N * pq_shadowfreq (S p) a b) +
           qof_nat N * (pq_shadowfreq (S p) a b - pq_shadowfreq (S (S p)) a b)))).
  - apply pq_qabs_mono_qeq. exact Hdec.
  - apply (Qle_trans _
      (Qabs (qof_nat (pq_vis_count u N a b) - qof_nat N * pq_shadowfreq (S p) a b) +
       Qabs (qof_nat N * (pq_shadowfreq (S p) a b - pq_shadowfreq (S (S p)) a b)))).
    + apply Qabs_triangle.
    + pose proof (k7_penalty_2step_eq N p). lra.
(* GRADE: T *)
Defined.

(* STRICT PENALTY TIGHTENING: the exact composed two-step penalty is        *)
(* STRICTLY below the generic composition N * (2 * slack (S p) +            *)
(* 2 * slack (S (S p))) for every positive horizon N - the quantitative     *)
(* increment of composing the penalties exactly instead of generically. *)
Theorem k7_compound_penalty_tighten : forall (N : nat) (p : nat),
  (0 < N)%nat ->
  qof_nat N * ((17#16) * pq_slack (S p)) <
  qof_nat N * ((2#1) * pq_slack (S p) + (2#1) * pq_slack (S (S p))).
Proof.
  intros N p HN.
  rewrite (k4_slack_rec (S p)).
  pose proof (k7_slack_gt0 (S p)) as Hs.
  pose proof (k7_qof_gt0 N HN) as Hq.
  assert (Hc : (0 < (17#16) * pq_slack (S p))%Q)
    by (apply Qmult_lt_0_compat; [unfold Qlt; cbn [Qnum Qden]; lia | exact Hs]).
  assert (Hrep : ((2#1) * pq_slack (S p) + (2#1) * ((1#16) * pq_slack (S p)))%Q
                 == ((17#8) * pq_slack (S p))) by ring.
  rewrite Hrep.
  assert (H178 : ((17#16) < (17#8))%Q)
    by (unfold Qlt; cbn [Qnum Qden]; lia).
  assert (Houter : ((17#16) * pq_slack (S p) < (17#8) * pq_slack (S p))%Q)
    by exact (Qmult_lt_compat_r (17#16) (17#8) (pq_slack (S p)) Hs H178).
  rewrite (Qmult_comm (qof_nat N) ((17#8) * pq_slack (S p))).
  rewrite (Qmult_comm (qof_nat N) ((17#16) * pq_slack (S p))).
  exact (Qmult_lt_compat_r _ _ (qof_nat N) Hq Houter).
(* GRADE: T *)
Defined.

(* -- *)
(* Section 3.  The depth-3 battery (the first depth-3 QI-instance           *)
(* certificates of the family: five orbits x three horizons x six intervals *)
(* = 90 slots) and the depth-4 spot battery (the first depth-4             *)
(* certificates: two orbits x horizon 2 x six intervals = 12 slots), plus   *)
(* value gates.  Zero floats, all vm_compute.                              *)
(* -- *)

(* The new period-4 orbit over {1/2, 1/4, 5/8, 3/8}, all points in [0,1);   *)
(* distinct from the k1 zero orbit, the k3 alternating orbit, the constant  *)
(* 3/8 orbit and the k4 3-cycle orbit. *)
Definition k7_orbit_quat : nat -> Q :=
  fun n => match Nat.modulo n 4 with
           | 0%nat => (1#2) | 1%nat => (1#4) | 2%nat => (5#8) | _ => (3#8)
           end.

Definition k7_orbit_of_tag (t : nat) : nat -> Q :=
  match t with
  | O => kik_orbit0
  | S O => pq_uconst
  | S (S O) => k3_orbit_alt
  | S (S (S O)) => k4_orbit_tri
  | _ => k7_orbit_quat
  end.

(* THE 90-SLOT DEPTH-3 QI-INSTANCE BATTERY: tags 0..4 x N in {2,4,7} x      *)
(* E1..E6 (qi_x16.v:570-575), checked against the depth-3 envelope          *)
(* N * (1 + slack 3). *)
Definition k7_slot_list : list (nat * nat * (Q * Q)) :=
  flat_map
    (fun t : nat =>
      flat_map
        (fun N : nat =>
          map (fun ab : Q * Q => (t, N, ab))
            (E1 :: E2 :: E3 :: E4 :: E5 :: E6 :: nil))
        (2%nat :: 4%nat :: 7%nat :: nil))
    (0%nat :: 1%nat :: 2%nat :: 3%nat :: 4%nat :: nil).

Definition k7_slot_ok (s : nat * nat * (Q * Q)) : bool :=
  match s with
  | (t, N, (a, b)) =>
      Qle_bool (k7_dev_depth 3 (k7_orbit_of_tag t) N a b)
               (qof_nat N * ((1#1) + pq_slack 3))
  end.

Definition k7_qi_battery : bool :=
  forallb k7_slot_ok k7_slot_list.

Definition k7_slot_count : nat := length k7_slot_list.

Example k7_slot_count_exact_ok : Nat.eqb k7_slot_count 90 = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k7_slot_count_ge72_ok : Nat.leb 72 k7_slot_count = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k7_qi_battery_ok : k7_qi_battery = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* THE 12-SLOT DEPTH-4 SPOT BATTERY: tags {0, 3} x N = 2 x E1..E6, checked  *)
(* against the depth-4 envelope N * (1 + slack 4). *)
Definition k7_depth4_slot_list : list (nat * nat * (Q * Q)) :=
  flat_map
    (fun t : nat =>
      map (fun ab : Q * Q => (t, 2%nat, ab))
        (E1 :: E2 :: E3 :: E4 :: E5 :: E6 :: nil))
    (0%nat :: 3%nat :: nil).

Definition k7_depth4_slot_ok (s : nat * nat * (Q * Q)) : bool :=
  match s with
  | (t, N, (a, b)) =>
      Qle_bool (k7_dev_depth 4 (k7_orbit_of_tag t) N a b)
               (qof_nat N * ((1#1) + pq_slack 4))
  end.

Definition k7_depth4_battery : bool :=
  forallb k7_depth4_slot_ok k7_depth4_slot_list.

Example k7_depth4_count_exact_ok : Nat.eqb (length k7_depth4_slot_list) 12 = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k7_depth4_battery_ok : k7_depth4_battery = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* Value gates. *)
Example k7_sf3_E4_gate :
  Qle_bool (Qabs (pq_shadowfreq 3 (fst E4) (snd E4) - (snd E4 - fst E4)))
           (pq_slack 3) = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k7_horizon_pin :
  Qeq_bool (qof_nat 7 * ((1#1) + pq_slack 3)) (14343#2048) = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k7_slack4_pin : Qeq_bool (pq_slack 4) (1#32768) = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k7_closed_spot_ok : Qeq_bool ((1#8) * k7_pow16 3) (pq_slack 4) = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* -- *)
(* Section 4.  The slice face anchor: k7_kernel_slice_face, the k7 holder   *)
(* of the k4_kernel_slice_face family, is declared and kept UNINHABITED     *)
(* (E-a anchor).  Section 1 proves the compound envelope strictly exceeds   *)
(* the additive stack and Section 2 transfers moduli with the exact         *)
(* composed penalty - both are algebraic compositions carrying zero         *)
(* orbit-structural analytic content; the depth-3/depth-4 batteries are     *)
(* instance-level evidence only.  No theorem above claims an inhabitant;    *)
(* the sharp sublinear Philipp-type modulus remains the registered open     *)
(* gap K1/G-2.                                                              *)
(* -- *)

Definition k7_kernel_slice_face (u : nat -> Q) (B : Q) : Prop :=
  pq_QI_pred u k4_phi_win B.

(* -- *)
(* Section 5.  Three designed-red negative controls (all expected red),     *)
(* plus the aggregate negation battery.  nc1 pins a WRONG slack value;      *)
(* nc2 asserts the compound equals the naive additive stack (refuted by     *)
(* k7_compound_overhead2_pos); nc3 asserts the exact composed two-step      *)
(* penalty sits under the deepest single-window penalty (refuted by the     *)
(* strict margin of k7_compound_penalty_tighten).                           *)
(* -- *)

Definition k7_nc1 : bool := Qeq_bool (pq_slack 3) (1#512).

Definition k7_nc2 : bool :=
  Qeq_bool (((1#1) + pq_slack 2) * ((1#1) + pq_slack 3))
           ((1#1) + (2#1) * pq_slack 2).

Definition k7_nc3 : bool :=
  Qle_bool (qof_nat 2 * ((17#16) * pq_slack 3)) (qof_nat 2 * pq_slack 4).

Example k7_nc1_red : k7_nc1 = false.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k7_nc2_red : k7_nc2 = false.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Example k7_nc3_red : k7_nc3 = false.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Definition k7_neg_battery : bool :=
  andb (negb k7_nc1) (andb (negb k7_nc2) (negb k7_nc3)).

Example k7_neg_battery_ok : k7_neg_battery = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* -- *)
(* Print Assumptions audit: every named face must report Closed under the   *)
(* global context (37 lines: 36 graded faces + the uninhabited slice face). *)
(* -- *)

Print Assumptions k7_pow16_eq.
Print Assumptions k7_pow16_pos.
Print Assumptions k7_pow16_rows_ok.
Print Assumptions k7_pow16_3_pin.
Print Assumptions k7_env_iter1_compat.
Print Assumptions k7_env_pow_ge1.
Print Assumptions k7_env_iter_ge1.
Print Assumptions k7_env_pow_mono.
Print Assumptions k7_env_iter_le_pow.
Print Assumptions k7_pow_expand2.
Print Assumptions k7_pow_expand3.
Print Assumptions k7_compound_overhead2_pos.
Print Assumptions k7_compound_overhead3_pos.
Print Assumptions k7_pow2_pin.
Print Assumptions k7_iter2_pin.
Print Assumptions k7_compound34_pin.
Print Assumptions k7_dev_depth1_compat.
Print Assumptions k7_slack_gt0.
Print Assumptions k7_qof_gt0.
Print Assumptions k7_penalty_2step_eq.
Print Assumptions k7_sf_pair_diff.
Print Assumptions k7_qi_compound_transfer.
Print Assumptions k7_compound_penalty_tighten.
Print Assumptions k7_slot_count_exact_ok.
Print Assumptions k7_slot_count_ge72_ok.
Print Assumptions k7_qi_battery_ok.
Print Assumptions k7_depth4_count_exact_ok.
Print Assumptions k7_depth4_battery_ok.
Print Assumptions k7_sf3_E4_gate.
Print Assumptions k7_horizon_pin.
Print Assumptions k7_slack4_pin.
Print Assumptions k7_closed_spot_ok.
Print Assumptions k7_kernel_slice_face.
Print Assumptions k7_nc1_red.
Print Assumptions k7_nc2_red.
Print Assumptions k7_nc3_red.
Print Assumptions k7_neg_battery_ok.
