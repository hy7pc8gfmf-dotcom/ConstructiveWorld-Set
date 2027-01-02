(* ConstructiveWorld-Set -- valley axis of the Giraudin SZB family, integer-exact face. References. The module's own batch receipts; no external anchor claimed here.
 Build. Rocq 9.3.0 (magic 60bc), single Live tree compile.
*)

(** * piu_zzc_valley_axis: the valley-axis law [2b = a0 + 2a1] as exact integer and rational arithmetic.

    Mission.  Formal engineering behind the VSZB seat reading
    (LIBRE3-VERDICTS-落岸批.md, seat VSZB, section 5.1, lines 3187-3193,
    six-row table at line 3166, dip bases at line 3190): on six grid rows of
    the Giraudin SZB family (arXiv:2609.37459) the row minimum of the
    closed-form irrationality-measure field was observed on the line
    x = 2y - 2, that is 2b = a0 + 2a1.  This module proves the integer-exact
    content of that law and nothing more:
      - the axis is the exact lattice boundary of activation of the P-adic
        grade [zz_cP] of piu_zz_constants.v ([c_P = max(0, 2b - a0 - 2a1)]);
      - the six rows, as integer triples, hit the axis with zero deviation
        (the reported abscissa equals [2b - 2a1] over [a1], exactly in Q);
      - the four dip bases of the paper lie on the axis;
      - the combination-constant skeleton [zz_Lambda] has an exact discrete
        kink across the axis in the a0 direction (step [dR - lP] on or left
        of the axis with [dR] in {0, 1}, step [dR] on or right of it, and
        [dR = +1] in the linear branch [R_lcm = a0 + 4a1 - 2b]) and a strict
        discrete minimum on the axis when [b <= 2a1] and [1 < lP]; in the b
        direction (configuration (5, 1+2i), both linear branches) the exact
        step is [-2 + (5/2) l2 + (dc_P) lP] with [dc_P] in {0, 1, 2};
      - the three families (ZZ2020 point, Bai point, paper dip rows and
        tier-2 slivers) all lie in the closed inactive half-space
        [2b <= a0 + 2a1]; only the ZZ2020 point is on the axis itself, the
        others sit at exact integer deviations -1, -2, -2, -11, -11.

    Not proved here (labels kept honest, anchor E-a): that the measure mu
    itself is minimized on the axis (the window term W has no closed-form
    slope in tree); anything about the ray-ownership band; anything about
    the number pi.  Every Theorem and every sign Lemma of Section 4
    carries a label in a leading comment: [unconditional], or
    [CONDITIONAL: hypotheses] for the sign statements
    (a0-direction kink: [b <= 2a1] and [1 < lP]; b-direction kink:
    [(5/2) l2 < 2] and [0 < lP] and [2 - (5/2) l2 < lP]).  The recorded
    rational face [zzc_ln5_rec] is a literature truncation exactly like
    [piu_zzc_ln2]; its identification with log 5 is not proved in tree.

    Dependencies.  Stdlib [ZArith], [QArith.QArith], [Lia], [Lqa], [List];
    the tree module [piu_zz_constants] (carrier [zzId], [zz_cP],
    [zz_R_lcm], [zz_Lambda], [zz_c2_51], [piu_zzc_ln2], [piu_zzc_W_223]).
    Read-only use of the LIVE tree; nothing there is modified.

    Constructivity.  Pure integer and rational arithmetic on the Set
    carriers [Z] and [Q]; no Reals, no classical logic, no axiom, no 承认式,
    no Hypothesis, no Section variable. *)

From Stdlib Require Import ZArith QArith.QArith QArith.Qabs Lia Lqa List Arith.
Require Import piu_zz_constants.
Import ListNotations.
Open Scope Q_scope.

(* ============================================================ *)
(*  Section 0.  Valley-axis definitions. *)
(* ============================================================ *)

(* Valley-axis deviation d = 2b - a0 - 2a1; the axis is d = 0 *)
Definition zzc_dev (a0 a1 b : Z) : Z := (2 * b - a0 - 2 * a1)%Z.

Definition zzc_on_axis (a0 a1 b : Z) : bool := Z.eqb (zzc_dev a0 a1 b) 0%Z.

(* Axis abscissa at fixed (a1, b): a0 = 2b - 2a1, an integer for every row *)
Definition zzc_axis_a0 (a1 b : Z) : Z := (2 * b - 2 * a1)%Z.

(* Axis ordinate at fixed (a0, a1): b* = (a0 + 2a1) / 2, integral iff a0 is even;
   for odd a0 the floor is the inactive-side lattice neighbour b_- *)
Definition zzc_axis_b (a0 a1 : Z) : Z := Z.div (a0 + 2 * a1) 2%Z.

(* Recorded rational face of log 5: 10-decimal truncation of 1.60943791243410...;
   literature face of the same status as [piu_zzc_ln2], not proved in tree *)
Definition zzc_ln5_rec : Q := (16094379124 # 10000000000).

(* Boolean identity faces on the tree carrier [zzId] (explicit form, as in piu_zz_constants.v) *)
Definition zzc_bT (x : bool) : Set := @zzId bool true x.
Definition zzc_bF (x : bool) : Set := @zzId bool false x.

Definition zzc_cP_zero_b (t : Z * Z * Z) : bool :=
  let '(a0, a1, b) := t in Z.eqb (zz_cP a0 a1 b) 0%Z.

Definition zzc_on_axis_b (t : Z * Z * Z) : bool :=
  let '(a0, a1, b) := t in zzc_on_axis a0 a1 b.

(* Valley 假设面 b <= 2a1 of the a0-direction theorem, as a boolean *)
Definition zzc_b_le_2a1_b (t : Z * Z * Z) : bool :=
  let '(_, a1, b) := t in Z.leb b (2 * a1)%Z.

(* ============================================================ *)
(*  Section 1.  The axis as the exact lattice boundary of c_P. *)
(* ============================================================ *)

(* [unconditional] *)
Theorem zzc_on_axis_spec : forall a0 a1 b : Z,
  zzc_on_axis a0 a1 b = true <-> (2 * b = a0 + 2 * a1)%Z.
Proof.
  intros a0 a1 b; unfold zzc_on_axis, zzc_dev; split; intro H.
  - apply Z.eqb_eq in H; lia.
  - apply Z.eqb_eq; lia.
Qed.

(* [unconditional] *)
Theorem zzc_cP_zero_iff : forall a0 a1 b : Z,
  zz_cP a0 a1 b = 0%Z <-> (2 * b <= a0 + 2 * a1)%Z.
Proof. intros a0 a1 b; unfold zz_cP, zzc_dev; split; intro H; lia. Qed.

(* [unconditional] *)
Theorem zzc_cP_eq_dev : forall a0 a1 b : Z,
  (0 <= zzc_dev a0 a1 b)%Z -> zz_cP a0 a1 b = zzc_dev a0 a1 b.
Proof. intros a0 a1 b H; unfold zz_cP, zzc_dev in *; lia. Qed.

(* [unconditional] *)
Theorem zzc_on_axis_cP_zero : forall a0 a1 b : Z,
  zzc_on_axis a0 a1 b = true -> zz_cP a0 a1 b = 0%Z.
Proof.
  intros a0 a1 b H; apply zzc_on_axis_spec in H; unfold zz_cP, zzc_dev in *; lia.
Qed.

(* [unconditional]  The axis is the exact lattice boundary of activation:
   from an on-axis point one unit up in b activates c_P to 2, and only an
   on-axis point does that. *)
Theorem zzc_axis_boundary_b : forall a0 a1 b : Z,
  zzc_on_axis a0 a1 b = true
  <-> (zz_cP a0 a1 b = 0%Z /\ zz_cP a0 a1 (b + 1) = 2%Z).
Proof.
  intros a0 a1 b; unfold zzc_on_axis, zzc_dev, zz_cP; split; intro H.
  - apply Z.eqb_eq in H; split; lia.
  - destruct H as [H1 H2]; apply Z.eqb_eq; lia.
Qed.

(* [unconditional]  Likewise one unit left in a0 activates c_P to 1. *)
Theorem zzc_axis_boundary_a0 : forall a0 a1 b : Z,
  zzc_on_axis a0 a1 b = true
  <-> (zz_cP a0 a1 b = 0%Z /\ zz_cP (a0 - 1) a1 b = 1%Z).
Proof.
  intros a0 a1 b; unfold zzc_on_axis, zzc_dev, zz_cP; split; intro H.
  - apply Z.eqb_eq in H; split; lia.
  - destruct H as [H1 H2]; apply Z.eqb_eq; lia.
Qed.

(* [unconditional]  Parity: the axis meets the integer lattice exactly above even a0. *)
Theorem zzc_axis_parity : forall a0 a1 b : Z,
  zzc_on_axis a0 a1 b = true -> Z.even a0 = true.
Proof.
  intros a0 a1 b H; apply zzc_on_axis_spec in H.
  apply Z.even_spec; exists (b - a1)%Z; lia.
Qed.

(* [unconditional] *)
Theorem zzc_axis_exists : forall a0 a1 : Z,
  Z.even a0 = true -> zzc_on_axis a0 a1 (zzc_axis_b a0 a1) = true.
Proof.
  intros a0 a1 H; apply Z.even_spec in H; destruct H as [k Hk].
  apply zzc_on_axis_spec; unfold zzc_axis_b; rewrite Hk.
  replace (2 * k + 2 * a1)%Z with ((k + a1) * 2)%Z by ring.
  rewrite Z.div_mul by lia; lia.
Qed.

(* [unconditional] *)
Theorem zzc_axis_misses_odd : forall a0 a1 b : Z,
  Z.odd a0 = true -> zzc_on_axis a0 a1 b = false.
Proof.
  intros a0 a1 b H; destruct (zzc_on_axis a0 a1 b) eqn:E; [| reflexivity].
  apply zzc_axis_parity in E.
  apply Z.odd_spec in H; apply Z.even_spec in E.
  destruct H as [m Hm]; destruct E as [n Hn]; lia.
Qed.

(* [unconditional]  For odd a0 the floor of b* is the inactive-side neighbour. *)
Theorem zzc_axis_b_odd : forall a0 a1 : Z,
  Z.odd a0 = true -> (2 * zzc_axis_b a0 a1 = a0 + 2 * a1 - 1)%Z.
Proof.
  intros a0 a1 H; apply Z.odd_spec in H; destruct H as [k Hk].
  unfold zzc_axis_b; rewrite Hk.
  replace (2 * k + 1 + 2 * a1)%Z with ((k + a1) * 2 + 1)%Z by ring.
  rewrite Z.div_add_l by lia.
  rewrite Z.div_small by lia.
  lia.
Qed.

(* [unconditional] *)
Theorem zzc_axis_b_even : forall a0 a1 : Z,
  Z.even a0 = true -> (2 * zzc_axis_b a0 a1 = a0 + 2 * a1)%Z.
Proof.
  intros a0 a1 H; apply Z.even_spec in H; destruct H as [k Hk].
  unfold zzc_axis_b; rewrite Hk.
  replace (2 * k + 2 * a1)%Z with ((k + a1) * 2)%Z by ring.
  rewrite Z.div_mul by lia; lia.
Qed.

(* [unconditional]  On the x = 1 ray the axis is met exactly at 2b = 3a, never for odd a. *)
Theorem zzc_axis_meets_ray : forall a b : Z,
  zzc_on_axis a a b = true <-> (2 * b = 3 * a)%Z.
Proof. intros a b; rewrite zzc_on_axis_spec; lia. Qed.

(* [unconditional] *)
Corollary zzc_ray_even_meets : forall k : Z, zzc_on_axis (2 * k) (2 * k) (3 * k) = true.
Proof. intros k; apply zzc_axis_meets_ray; lia. Qed.

(* ============================================================ *)
(*  Section 2.  Exact discrete steps of the integer ingredients. *)
(* ============================================================ *)

Lemma zzQ_of_Z_add : forall m n : Z, zzQ_of_Z (m + n) == zzQ_of_Z m + zzQ_of_Z n.
Proof. intros m n; unfold zzQ_of_Z, Qeq; simpl; ring. Qed.

Lemma zzQ_of_Z_sub : forall m n : Z, zzQ_of_Z (m - n) == zzQ_of_Z m - zzQ_of_Z n.
Proof. intros m n; unfold zzQ_of_Z, Qeq; simpl; ring. Qed.

Lemma zzQ_of_Z_band01 : forall d : Z, (0 <= d <= 1)%Z -> 0 <= zzQ_of_Z d <= 1.
Proof. intros d H; unfold zzQ_of_Z, Qle; simpl; lia. Qed.

Lemma zzc_R_lcm_step_back_le : forall a0 a1 b : Z,
  (0 <= zz_R_lcm a0 a1 b - zz_R_lcm (a0 - 1) a1 b <= 1)%Z.
Proof. intros; unfold zz_R_lcm; lia. Qed.

(* In its linear branch R_lcm = a0 + 4a1 - 2b has exact a0-step +1 *)
Lemma zzc_R_lcm_step_lin : forall a0 a1 b : Z,
  (3 * b - 4 * a1 <= a0)%Z -> (zz_R_lcm (a0 + 1) a1 b - zz_R_lcm a0 a1 b = 1)%Z.
Proof. intros a0 a1 b H; unfold zz_R_lcm; lia. Qed.

(* and exact b-step -2 *)
Lemma zzc_R_lcm_step_b_lin : forall a0 a1 b : Z,
  (3 * (b + 1) - 4 * a1 <= a0)%Z -> (zz_R_lcm a0 a1 (b + 1) - zz_R_lcm a0 a1 b = (-2))%Z.
Proof. intros a0 a1 b H; unfold zz_R_lcm; lia. Qed.

Lemma zzc_cP_step_left : forall a0 a1 b : Z,
  (0 <= zzc_dev a0 a1 b)%Z -> zz_cP a0 a1 b = (zz_cP (a0 - 1) a1 b - 1)%Z.
Proof. intros; unfold zz_cP, zzc_dev in *; lia. Qed.

Lemma zzc_cP_step_right : forall a0 a1 b : Z,
  (zzc_dev a0 a1 b <= 0)%Z -> zz_cP (a0 + 1) a1 b = zz_cP a0 a1 b.
Proof. intros; unfold zz_cP, zzc_dev in *; lia. Qed.

Lemma zzc_cP_step_b : forall a0 a1 b : Z,
  (0 <= zz_cP a0 a1 (b + 1) - zz_cP a0 a1 b <= 2)%Z.
Proof. intros; unfold zz_cP, zzc_dev in *; lia. Qed.

(* c_2 in the configuration (5, 1+2i) on the branch b <= 2a1: exact form *)
Lemma zzc_c2_51_eq : forall a1 b : Z,
  (b <= 2 * a1)%Z -> zz_c2_51 a1 b == 5 * zzQ_of_Z a1 - (5 # 2) * zzQ_of_Z b.
Proof.
  intros a1 b Hb; unfold zz_c2_51, zz_c2g.
  destruct (Z.leb_spec b (2 * a1)) as [H | H]; [| lia].
  cbv iota.
  change (zzQmax (3 # 2) (zzQmax (1 # 1) (1 # 1))) with (3 # 2).
  unfold zzQ_of_Z; ring.
Qed.

(* ============================================================ *)
(*  Section 3.  Exact discrete steps of the Lambda skeleton. *)
(* ============================================================ *)

(* [unconditional]  a0 direction, on or left of the axis (0 <= dev):
   step = dR - lP with dR in {0, 1}.  Holds for every lp, lm, Wx, l2, lP. *)
Theorem zzc_Lambda_step_left : forall (a0 a1 b : Z) (lp lm Wx l2 lP : Q),
  (0 <= zzc_dev a0 a1 b)%Z ->
  zz_Lambda a0 a1 b lp lm Wx l2 lP - zz_Lambda (a0 - 1) a1 b lp lm Wx l2 lP
  == zzQ_of_Z (zz_R_lcm a0 a1 b) - zzQ_of_Z (zz_R_lcm (a0 - 1) a1 b) - lP.
Proof.
  intros a0 a1 b lp lm Wx l2 lP Hd.
  pose proof (zzc_cP_step_left a0 a1 b Hd) as Hc.
  unfold zz_Lambda; rewrite Hc, zzQ_of_Z_sub; unfold zzQ_of_Z; ring.
Qed.

(* [unconditional]  a0 direction, on or right of the axis (dev <= 0):
   step = dR, c_P constant.  Holds for every lp, lm, Wx, l2, lP. *)
Theorem zzc_Lambda_step_right : forall (a0 a1 b : Z) (lp lm Wx l2 lP : Q),
  (zzc_dev a0 a1 b <= 0)%Z ->
  zz_Lambda (a0 + 1) a1 b lp lm Wx l2 lP - zz_Lambda a0 a1 b lp lm Wx l2 lP
  == zzQ_of_Z (zz_R_lcm (a0 + 1) a1 b - zz_R_lcm a0 a1 b).
Proof.
  intros a0 a1 b lp lm Wx l2 lP Hd.
  pose proof (zzc_cP_step_right a0 a1 b Hd) as Hc.
  unfold zz_Lambda; rewrite Hc, zzQ_of_Z_sub; unfold zzQ_of_Z; ring.
Qed.

(* [unconditional]  b direction, configuration (5, 1+2i), linear R branch and
   c_2 branch b + 1 <= 2a1: step = -2 + (5/2) l2 + (dc_P) lP. *)
Theorem zzc_Lambda_step_b : forall (a0 a1 b : Z) (Wx l2 lP : Q),
  (3 * (b + 1) - 4 * a1 <= a0)%Z -> (b + 1 <= 2 * a1)%Z ->
  zz_Lambda a0 a1 (b + 1) (3 # 2) (1 # 1) Wx l2 lP
  - zz_Lambda a0 a1 b (3 # 2) (1 # 1) Wx l2 lP
  == -2 + (5 # 2) * l2
     + (zzQ_of_Z (zz_cP a0 a1 (b + 1)) - zzQ_of_Z (zz_cP a0 a1 b)) * lP.
Proof.
  intros a0 a1 b Wx l2 lP HR Hb.
  assert (HRs : zz_R_lcm a0 a1 (b + 1) = (zz_R_lcm a0 a1 b - 2)%Z)
    by (pose proof (zzc_R_lcm_step_b_lin a0 a1 b HR); lia).
  assert (Hb0 : (b <= 2 * a1)%Z) by lia.
  pose proof (zzc_c2_51_eq a1 b Hb0) as Hc0.
  pose proof (zzc_c2_51_eq a1 (b + 1) Hb) as Hc1.
  unfold zz_Lambda; rewrite HRs.
  change (zz_c2g (3 # 2) (1 # 1) a1 b) with (zz_c2_51 a1 b).
  change (zz_c2g (3 # 2) (1 # 1) a1 (b + 1)) with (zz_c2_51 a1 (b + 1)).
  rewrite Hc0, Hc1, zzQ_of_Z_sub, zzQ_of_Z_add; unfold zzQ_of_Z; ring.
Qed.

(* ============================================================ *)
(*  Section 4.  Kink signs. *)
(* ============================================================ *)

(* [CONDITIONAL: 1 < lP]  Moving left away from the axis raises Lambda. *)
Lemma zzc_step_up_lt : forall (a0 a1 b : Z) (lp lm Wx l2 lP : Q),
  (0 <= zzc_dev a0 a1 b)%Z -> 1 < lP ->
  zz_Lambda a0 a1 b lp lm Wx l2 lP < zz_Lambda (a0 - 1) a1 b lp lm Wx l2 lP.
Proof.
  intros a0 a1 b lp lm Wx l2 lP Hd HlP.
  pose proof (zzc_Lambda_step_left a0 a1 b lp lm Wx l2 lP Hd) as Hs.
  pose proof (zzQ_of_Z_band01 (zz_R_lcm a0 a1 b - zz_R_lcm (a0 - 1) a1 b)
                  (zzc_R_lcm_step_back_le a0 a1 b)) as HQ.
  pose proof (zzQ_of_Z_sub (zz_R_lcm a0 a1 b) (zz_R_lcm (a0 - 1) a1 b)) as Hsplit.
  lra.
Qed.

(* [CONDITIONAL: linear R branch 3b - 4a1 <= a0, dev <= 0]
   Moving right away from the axis raises Lambda; no 假设面 on lP. *)
Lemma zzc_step_right_pos : forall (a0 a1 b : Z) (lp lm Wx l2 lP : Q),
  (3 * b - 4 * a1 <= a0)%Z -> (zzc_dev a0 a1 b <= 0)%Z ->
  zz_Lambda a0 a1 b lp lm Wx l2 lP < zz_Lambda (a0 + 1) a1 b lp lm Wx l2 lP.
Proof.
  intros a0 a1 b lp lm Wx l2 lP Hbr Hd.
  pose proof (zzc_Lambda_step_right a0 a1 b lp lm Wx l2 lP Hd) as Hs.
  rewrite zzc_R_lcm_step_lin in Hs by exact Hbr.
  assert (H1 : zzQ_of_Z 1 == 1) by (unfold zzQ_of_Z; ring).
  lra.
Qed.

(* [CONDITIONAL: b <= 2a1]  Exact value of Lambda to the right of the axis. *)
Lemma zzc_right_chain : forall (a1 b : Z) (lp lm Wx l2 lP : Q),
  (b <= 2 * a1)%Z -> forall k : nat,
  zz_Lambda (zzc_axis_a0 a1 b + Z.of_nat k) a1 b lp lm Wx l2 lP
  == zz_Lambda (zzc_axis_a0 a1 b) a1 b lp lm Wx l2 lP + zzQ_of_Z (Z.of_nat k).
Proof.
  intros a1 b lp lm Wx l2 lP Hba k; induction k as [| k IH].
  - rewrite Nat2Z.inj_0, Z.add_0_r; unfold zzQ_of_Z; ring.
  - rewrite Nat2Z.inj_succ, <- Z.add_1_r.
    replace (zzc_axis_a0 a1 b + (Z.of_nat k + 1))%Z
      with ((zzc_axis_a0 a1 b + Z.of_nat k) + 1)%Z by ring.
    assert (Hx : (3 * b - 4 * a1 <= zzc_axis_a0 a1 b + Z.of_nat k)%Z)
      by (unfold zzc_axis_a0; lia).
    assert (Hd : (zzc_dev (zzc_axis_a0 a1 b + Z.of_nat k) a1 b <= 0)%Z)
      by (unfold zzc_dev, zzc_axis_a0; lia).
    pose proof (zzc_Lambda_step_right (zzc_axis_a0 a1 b + Z.of_nat k) a1 b lp lm Wx l2 lP Hd) as Hs.
    rewrite zzc_R_lcm_step_lin in Hs by exact Hx.
    rewrite zzQ_of_Z_add.
    assert (H1 : zzQ_of_Z 1 == 1) by (unfold zzQ_of_Z; ring).
    lra.
Qed.

(* [CONDITIONAL: 1 < lP]  Each unit step to the left of the axis raises Lambda. *)
Lemma zzc_left_step : forall (a1 b : Z) (lp lm Wx l2 lP : Q) (k : nat),
  1 < lP ->
  zz_Lambda (zzc_axis_a0 a1 b - Z.of_nat k) a1 b lp lm Wx l2 lP
  < zz_Lambda (zzc_axis_a0 a1 b - Z.of_nat (S k)) a1 b lp lm Wx l2 lP.
Proof.
  intros a1 b lp lm Wx l2 lP k HlP.
  rewrite Nat2Z.inj_succ, <- Z.add_1_r.
  assert (H : zz_Lambda (zzc_axis_a0 a1 b - Z.of_nat k) a1 b lp lm Wx l2 lP
              < zz_Lambda ((zzc_axis_a0 a1 b - Z.of_nat k) - 1) a1 b lp lm Wx l2 lP).
  { apply zzc_step_up_lt; [unfold zzc_dev, zzc_axis_a0; lia | exact HlP]. }
  replace (zzc_axis_a0 a1 b - Z.of_nat k - 1)%Z
    with (zzc_axis_a0 a1 b - (Z.of_nat k + 1))%Z in H by ring.
  exact H.
Qed.

(* [CONDITIONAL: 1 < lP]  The axis abscissa beats every lattice point to its left. *)
Lemma zzc_left_chain_lt : forall (a1 b : Z) (lp lm Wx l2 lP : Q),
  1 < lP -> forall k : nat,
  zz_Lambda (zzc_axis_a0 a1 b) a1 b lp lm Wx l2 lP
  < zz_Lambda (zzc_axis_a0 a1 b - Z.of_nat (S k)) a1 b lp lm Wx l2 lP.
Proof.
  intros a1 b lp lm Wx l2 lP HlP k; induction k as [| k IH].
  - change (Z.of_nat 1)%Z with 1%Z.
    apply zzc_step_up_lt; [unfold zzc_dev, zzc_axis_a0; lia | exact HlP].
  - pose proof (zzc_left_step a1 b lp lm Wx l2 lP (S k) HlP) as Hs. lra.
Qed.

(* [CONDITIONAL: b <= 2a1, 1 < lP]
   The discrete valley of the Lambda skeleton along a0: the unique strict
   minimum of the row (a1, b) sits on the axis abscissa 2b - 2a1. *)
Theorem zzc_Lambda_valley_a0 : forall (a1 b : Z) (lp lm Wx l2 lP : Q),
  (b <= 2 * a1)%Z -> 1 < lP ->
  forall a0 : Z, a0 <> zzc_axis_a0 a1 b ->
  zz_Lambda (zzc_axis_a0 a1 b) a1 b lp lm Wx l2 lP < zz_Lambda a0 a1 b lp lm Wx l2 lP.
Proof.
  intros a1 b lp lm Wx l2 lP Hba HlP a0 Hne.
  destruct (Z_lt_le_dec (zzc_axis_a0 a1 b) a0) as [Hgt | Hle].
  - pose proof (zzc_right_chain a1 b lp lm Wx l2 lP Hba
                  (Z.to_nat (a0 - zzc_axis_a0 a1 b))) as HR.
    assert (Hm : Z.of_nat (Z.to_nat (a0 - zzc_axis_a0 a1 b)) = (a0 - zzc_axis_a0 a1 b)%Z)
      by (apply Z2Nat.id; lia).
    rewrite Hm in HR.
    replace (zzc_axis_a0 a1 b + (a0 - zzc_axis_a0 a1 b))%Z with a0 in HR by ring.
    assert (HQ : 1 <= zzQ_of_Z (a0 - zzc_axis_a0 a1 b))
      by (unfold zzQ_of_Z, Qle; simpl; lia).
    lra.
  - destruct (Z.to_nat (zzc_axis_a0 a1 b - a0)) as [| m] eqn:E.
    + exfalso.
      assert (Hm : Z.of_nat (Z.to_nat (zzc_axis_a0 a1 b - a0)) = (zzc_axis_a0 a1 b - a0)%Z)
        by (apply Z2Nat.id; lia).
      rewrite E in Hm. cbn in Hm. lia.
    + pose proof (zzc_left_chain_lt a1 b lp lm Wx l2 lP HlP m) as HL.
      assert (Hm : Z.of_nat (S m) = (zzc_axis_a0 a1 b - a0)%Z)
        by (rewrite <- E; apply Z2Nat.id; lia).
      rewrite Hm in HL.
      replace (zzc_axis_a0 a1 b - (zzc_axis_a0 a1 b - a0))%Z with a0 in HL by lia.
      exact HL.
Qed.

(* [CONDITIONAL: (5/2) l2 < 2]  b direction, inactive side (dev <= -2): Lambda falls toward the axis. *)
Lemma zzc_step_b_inactive_neg : forall (a0 a1 b : Z) (Wx l2 lP : Q),
  (3 * (b + 1) - 4 * a1 <= a0)%Z -> (b + 1 <= 2 * a1)%Z ->
  (zzc_dev a0 a1 b <= -2)%Z -> (5 # 2) * l2 < 2 ->
  zz_Lambda a0 a1 (b + 1) (3 # 2) (1 # 1) Wx l2 lP < zz_Lambda a0 a1 b (3 # 2) (1 # 1) Wx l2 lP.
Proof.
  intros a0 a1 b Wx l2 lP HR Hb Hd Hl2.
  pose proof (zzc_Lambda_step_b a0 a1 b Wx l2 lP HR Hb) as Hs.
  assert (Hc : zz_cP a0 a1 (b + 1) = zz_cP a0 a1 b) by (unfold zz_cP, zzc_dev in *; lia).
  rewrite Hc in Hs.
  assert (Hz : (zzQ_of_Z (zz_cP a0 a1 b) - zzQ_of_Z (zz_cP a0 a1 b)) * lP == 0) by ring.
  rewrite Hz in Hs; lra.
Qed.

(* [CONDITIONAL: 0 < lP, 2 - (5/2) l2 < lP]  b direction, active side (dev >= -1): Lambda rises away from the axis. *)
Lemma zzc_step_b_active_pos : forall (a0 a1 b : Z) (Wx l2 lP : Q),
  (3 * (b + 1) - 4 * a1 <= a0)%Z -> (b + 1 <= 2 * a1)%Z ->
  (-1 <= zzc_dev a0 a1 b)%Z -> 0 < lP -> 2 - (5 # 2) * l2 < lP ->
  zz_Lambda a0 a1 b (3 # 2) (1 # 1) Wx l2 lP < zz_Lambda a0 a1 (b + 1) (3 # 2) (1 # 1) Wx l2 lP.
Proof.
  intros a0 a1 b Wx l2 lP HR Hb Hd HP HlP.
  pose proof (zzc_Lambda_step_b a0 a1 b Wx l2 lP HR Hb) as Hs.
  assert (Hcase : (zz_cP a0 a1 (b + 1) - zz_cP a0 a1 b = 1)%Z
                  \/ (zz_cP a0 a1 (b + 1) - zz_cP a0 a1 b = 2)%Z)
    by (unfold zz_cP, zzc_dev in *; lia).
  assert (H1 : zzQ_of_Z 1 == 1) by (unfold zzQ_of_Z; ring).
  assert (H2 : zzQ_of_Z 2 == 2) by (unfold zzQ_of_Z; ring).
  destruct Hcase as [Hd1 | Hd2].
  - replace (zz_cP a0 a1 (b + 1)) with (zz_cP a0 a1 b + 1)%Z in Hs by lia.
    rewrite zzQ_of_Z_add, H1 in Hs.
    assert (Hr : (zzQ_of_Z (zz_cP a0 a1 b) + 1 - zzQ_of_Z (zz_cP a0 a1 b)) * lP == 1 * lP) by ring.
    rewrite Hr in Hs; lra.
  - replace (zz_cP a0 a1 (b + 1)) with (zz_cP a0 a1 b + 2)%Z in Hs by lia.
    rewrite zzQ_of_Z_add, H2 in Hs.
    assert (Hr : (zzQ_of_Z (zz_cP a0 a1 b) + 2 - zzQ_of_Z (zz_cP a0 a1 b)) * lP == 2 * lP) by ring.
    rewrite Hr in Hs; lra.
Qed.

(* ============================================================ *)
(*  Section 5.  Recorded faces discharging the kink hypotheses. *)
(* ============================================================ *)

(* [unconditional about the recorded face] *)
Lemma zzc_ln5_rec_gt1 : 1 < zzc_ln5_rec.
Proof. unfold zzc_ln5_rec, Qlt; simpl; lia. Qed.

(* [unconditional about the recorded face] *)
Lemma zzc_ln2_face_inactive : (5 # 2) * piu_zzc_ln2 < 2.
Proof. unfold Qlt; simpl; lia. Qed.

(* [unconditional about the recorded faces] *)
Lemma zzc_ln2_ln5_face_active : 2 - (5 # 2) * piu_zzc_ln2 < zzc_ln5_rec.
Proof. unfold zzc_ln5_rec, Qlt; simpl; lia. Qed.

(* [unconditional about the recorded faces]
   Valley of the Lambda skeleton along a0 at l2 = piu_zzc_ln2, lP = zzc_ln5_rec,
   configuration (5, 1+2i): CONDITIONAL on b <= 2a1 only. *)
Corollary zzc_Lambda_valley_a0_faces : forall (a1 b : Z) (Wx : Q),
  (b <= 2 * a1)%Z -> forall a0 : Z, a0 <> zzc_axis_a0 a1 b ->
  zz_Lambda (zzc_axis_a0 a1 b) a1 b (3 # 2) (1 # 1) Wx piu_zzc_ln2 zzc_ln5_rec
  < zz_Lambda a0 a1 b (3 # 2) (1 # 1) Wx piu_zzc_ln2 zzc_ln5_rec.
Proof.
  intros a1 b Wx Hba a0 Hne.
  apply zzc_Lambda_valley_a0; [exact Hba | exact zzc_ln5_rec_gt1 | exact Hne].
Qed.

(* ============================================================ *)
(*  Section 6.  Six grid rows: zero deviation, Set-carried boolean faces. *)
(* ============================================================ *)

(* Grid A rows y = b/50 = 1.42, 1.46, 1.50, 1.52, 1.54, 1.58 (LIBRE3 line 3166)
   as integer triples (a0, a1, b) with a0 = 2b - 2a1 *)
Definition zzc_rows6 : list (Z * Z * Z) :=
  [(42%Z, 50%Z, 71%Z); (46%Z, 50%Z, 73%Z); (50%Z, 50%Z, 75%Z);
   (52%Z, 50%Z, 76%Z); (54%Z, 50%Z, 77%Z); (58%Z, 50%Z, 79%Z)].

(* Reported row-minimum abscissae x = 0.84, 0.92, 1.00, 1.04, 1.08, 1.16 *)
Definition zzc_rows6_x_rep : list Q :=
  [(84 # 100); (92 # 100); (100 # 100); (104 # 100); (108 # 100); (116 # 100)].

(* Zero deviation of one row: on the axis, and reported x equals
   both a0/a1 and the axis value 2y - 2, exactly in Q *)
Definition zzc_row_zero_dev (t : Z * Z * Z) (xrep : Q) : bool :=
  let '(a0, a1, b) := t in
  andb (zzc_on_axis a0 a1 b)
       (andb (Qeq_bool xrep (zzQ_of_Z a0 / zzQ_of_Z a1))
             (Qeq_bool xrep (2 * (zzQ_of_Z b / zzQ_of_Z a1) - 2))).

Definition zzc_rows6_zero_dev : bool :=
  forallb (fun p => zzc_row_zero_dev (fst p) (snd p)) (combine zzc_rows6 zzc_rows6_x_rep).

(* [unconditional] *)
Theorem zzc_rows6_len : zzNatEqT (length zzc_rows6) 6%nat.
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional]  Six rows, zero deviation. *)
Theorem zzc_rows6_zero_dev_true : zzc_bT zzc_rows6_zero_dev.
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional] *)
Theorem zzc_row1_zero_dev :
  zzc_bT (zzc_row_zero_dev (42%Z, 50%Z, 71%Z) (84 # 100)).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional] *)
Theorem zzc_row2_zero_dev :
  zzc_bT (zzc_row_zero_dev (46%Z, 50%Z, 73%Z) (92 # 100)).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional] *)
Theorem zzc_row3_zero_dev :
  zzc_bT (zzc_row_zero_dev (50%Z, 50%Z, 75%Z) (100 # 100)).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional] *)
Theorem zzc_row4_zero_dev :
  zzc_bT (zzc_row_zero_dev (52%Z, 50%Z, 76%Z) (104 # 100)).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional] *)
Theorem zzc_row5_zero_dev :
  zzc_bT (zzc_row_zero_dev (54%Z, 50%Z, 77%Z) (108 # 100)).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional] *)
Theorem zzc_row6_zero_dev :
  zzc_bT (zzc_row_zero_dev (58%Z, 50%Z, 79%Z) (116 # 100)).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional]  Every row satisfies the valley 假设面 b <= 2a1. *)
Theorem zzc_rows6_valley_hypothesis : zzc_bT (forallb zzc_b_le_2a1_b zzc_rows6).
Proof. vm_compute. exact zz_id_refl. Qed.

(* ============================================================ *)
(*  Section 7.  Four dip bases on the axis. *)
(* ============================================================ *)

(* Paper dip bases (x, y) = (1, 3/2), (3/2, 7/4), (4/3, 5/3), (10/7, 12/7)
   as integer triples (a0, a1, b) (LIBRE3 line 3190) *)
Definition zzc_bases4 : list (Z * Z * Z) :=
  [(2%Z, 2%Z, 3%Z); (6%Z, 4%Z, 7%Z); (4%Z, 3%Z, 5%Z); (10%Z, 7%Z, 12%Z)].

Definition zzc_bases4_xy : list (Q * Q) :=
  [((1 # 1), (3 # 2)); ((3 # 2), (7 # 4)); ((4 # 3), (5 # 3)); ((10 # 7), (12 # 7))].

(* [unconditional] *)
Theorem zzc_bases4_len : zzNatEqT (length zzc_bases4) 4%nat.
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional]  Four dip bases on the axis. *)
Theorem zzc_bases4_on_axis : zzc_bT (forallb zzc_on_axis_b zzc_bases4).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional] *)
Theorem zzc_bases4_cP_zero : zzc_bT (forallb zzc_cP_zero_b zzc_bases4).
Proof. vm_compute. exact zz_id_refl. Qed.

(* The (x, y) faces satisfy x = 2y - 2 exactly in Q *)
Definition zzc_xy_on_axis_b (p : Q * Q) : bool :=
  Qeq_bool (fst p) (2 * snd p - 2).

(* [unconditional] *)
Theorem zzc_bases4_xy_on_axis : zzc_bT (forallb zzc_xy_on_axis_b zzc_bases4_xy).
Proof. vm_compute. exact zz_id_refl. Qed.

(* The triples are exactly the (x, y) faces over a1 *)
Definition zzc_triple_matches_xy (t : Z * Z * Z) (p : Q * Q) : bool :=
  let '(a0, a1, b) := t in
  andb (Qeq_bool (zzQ_of_Z a0 / zzQ_of_Z a1) (fst p))
       (Qeq_bool (zzQ_of_Z b / zzQ_of_Z a1) (snd p)).

(* [unconditional] *)
Theorem zzc_bases4_triples_match_xy :
  zzc_bT (forallb (fun z => zzc_triple_matches_xy (fst z) (snd z))
                          (combine zzc_bases4 zzc_bases4_xy)).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional] *)
Theorem zzc_bases4_valley_hypothesis : zzc_bT (forallb zzc_b_le_2a1_b zzc_bases4).
Proof. vm_compute. exact zz_id_refl. Qed.

(* ============================================================ *)
(*  Section 8.  Three families: ZZ2020, Bai, new points (dip rows, tier-2 slivers). *)
(* ============================================================ *)

Definition zzc_fam_zz : Z * Z * Z := (2%Z, 2%Z, 3%Z).
Definition zzc_fam_bai : Z * Z * Z := (1857%Z, 1857%Z, 2785%Z).
Definition zzc_fam_dip1 : Z * Z * Z := (15000%Z, 10000%Z, 17499%Z).
Definition zzc_fam_dip2 : Z * Z * Z := (4952%Z, 3714%Z, 6189%Z).
Definition zzc_fam_sliver1 : Z * Z * Z := (20001%Z, 20000%Z, 29995%Z).
Definition zzc_fam_sliver2 : Z * Z * Z := (50001%Z, 50000%Z, 74995%Z).

Definition zzc_family6 : list (Z * Z * Z) :=
  [zzc_fam_zz; zzc_fam_bai; zzc_fam_dip1; zzc_fam_dip2; zzc_fam_sliver1; zzc_fam_sliver2].

(* [unconditional]  All six members lie in the closed inactive half-space 2b <= a0 + 2a1 (c_P = 0). *)
Theorem zzc_family6_cP_zero : zzc_bT (forallb zzc_cP_zero_b zzc_family6).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional]  Only the ZZ2020 point is on the axis itself. *)
Theorem zzc_family6_on_axis_flags :
  zzc_bT
    (andb (zzc_on_axis 2%Z 2%Z 3%Z)
      (andb (negb (zzc_on_axis 1857%Z 1857%Z 2785%Z))
        (andb (negb (zzc_on_axis 15000%Z 10000%Z 17499%Z))
          (andb (negb (zzc_on_axis 4952%Z 3714%Z 6189%Z))
            (andb (negb (zzc_on_axis 20001%Z 20000%Z 29995%Z))
                  (negb (zzc_on_axis 50001%Z 50000%Z 74995%Z))))))).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional] *)
Theorem zzc_zz_on_axis : zzc_bT (zzc_on_axis 2%Z 2%Z 3%Z).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional] *)
Theorem zzc_bai_off_axis : zzc_bF (zzc_on_axis 1857%Z 1857%Z 2785%Z).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional]  Exact integer deviations from the axis. *)
Theorem zzc_zz_dev : zzZeqT (zzc_dev 2%Z 2%Z 3%Z) 0%Z.
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional] *)
Theorem zzc_bai_dev : zzZeqT (zzc_dev 1857%Z 1857%Z 2785%Z) (-1)%Z.
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional] *)
Theorem zzc_dip_devs :
  zzc_bT (andb (Z.eqb (zzc_dev 15000%Z 10000%Z 17499%Z) (-2)%Z)
                       (Z.eqb (zzc_dev 4952%Z 3714%Z 6189%Z) (-2)%Z)).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional] *)
Theorem zzc_sliver_devs :
  zzc_bT (andb (Z.eqb (zzc_dev 20001%Z 20000%Z 29995%Z) (-11)%Z)
                       (Z.eqb (zzc_dev 50001%Z 50000%Z 74995%Z) (-11)%Z)).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional]  Bai: a0 odd, so its column a0 = a1 = 1857 never meets the
   axis (zzc_axis_misses_odd); its ordinate 2785 is the inactive-side floor
   neighbour of b* = 2785.5 (zzc_axis_b_odd). *)
Theorem zzc_bai_a0_odd : zzc_bT (Z.odd 1857%Z).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional] *)
Theorem zzc_bai_axis_b : zzZeqT (zzc_axis_b 1857%Z 1857%Z) 2785%Z.
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional]  Dip rows: a0 even, axis ordinate integral (zzc_axis_b_even),
   the dip row sits one step below it. *)
Theorem zzc_dip_axis_b :
  zzc_bT (andb (Z.eqb (zzc_axis_b 15000%Z 10000%Z) 17500%Z)
                       (Z.eqb (zzc_axis_b 4952%Z 3714%Z) 6190%Z)).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional] *)
Theorem zzc_dip_a0_even :
  zzc_bT (andb (Z.even 15000%Z) (Z.even 4952%Z)).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional]  Slivers: a0 odd, inactive floor neighbours 30000 and 75000,
   the sliver ordinates sit five steps below them. *)
Theorem zzc_sliver_axis_b :
  zzc_bT (andb (Z.eqb (zzc_axis_b 20001%Z 20000%Z) 30000%Z)
                       (Z.eqb (zzc_axis_b 50001%Z 50000%Z) 75000%Z)).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional]  Every family member satisfies the a0-valley 假设面 b <= 2a1. *)
Theorem zzc_family6_valley_hypothesis : zzc_bT (forallb zzc_b_le_2a1_b zzc_family6).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional]  Bai lies on the x = 1 ray below y = 3/2 (2b = 3a - 1); the
   ray meets the axis only at 2b = 3a (zzc_axis_meets_ray), here at the
   doubled point (1858, 1858, 2787). *)
Theorem zzc_bai_ray_below_meet :
  zzc_bT (andb (Z.eqb (2 * 2785)%Z (3 * 1857 - 1)%Z)
                       (zzc_on_axis 1858%Z 1858%Z 2787%Z)).
Proof. vm_compute. exact zz_id_refl. Qed.

(* ============================================================ *)
(*  Section 9.  Instance-level kink checks of the Lambda skeleton at the recorded faces. *)
(* ============================================================ *)

Definition zzc_Lam51 (t : Z * Z * Z) : Q :=
  let '(a0, a1, b) := t in
  zz_Lambda a0 a1 b (3 # 2) (1 # 1) piu_zzc_W_223 piu_zzc_ln2 zzc_ln5_rec.

(* Strict a0-direction kink at the point: Lambda(a0) < Lambda(a0 - 1) and Lambda(a0) < Lambda(a0 + 1) *)
Definition zzc_kink_a0_b (t : Z * Z * Z) : bool :=
  let '(a0, a1, b) := t in
  andb (zzQlt_bool (zzc_Lam51 (a0, a1, b)) (zzc_Lam51 ((a0 - 1)%Z, a1, b)))
       (zzQlt_bool (zzc_Lam51 (a0, a1, b)) (zzc_Lam51 ((a0 + 1)%Z, a1, b))).

(* Strict b-direction kink at the point: Lambda(b) < Lambda(b - 1) and Lambda(b) < Lambda(b + 1) *)
Definition zzc_kink_b_b (t : Z * Z * Z) : bool :=
  let '(a0, a1, b) := t in
  andb (zzQlt_bool (zzc_Lam51 (a0, a1, b)) (zzc_Lam51 (a0, a1, (b - 1)%Z)))
       (zzQlt_bool (zzc_Lam51 (a0, a1, b)) (zzc_Lam51 (a0, a1, (b + 1)%Z))).

(* [unconditional about the recorded faces]  Six rows: exact kink on the axis abscissa. *)
Theorem zzc_rows6_kink_a0 : zzc_bT (forallb zzc_kink_a0_b zzc_rows6).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional about the recorded faces] *)
Theorem zzc_bases4_kink_a0 : zzc_bT (forallb zzc_kink_a0_b zzc_bases4).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional about the recorded faces] *)
Theorem zzc_bases4_kink_b : zzc_bT (forallb zzc_kink_b_b zzc_bases4).
Proof. vm_compute. exact zz_id_refl. Qed.

(* The axis point of the row a family member lies on *)
Definition zzc_axis_point (t : Z * Z * Z) : Z * Z * Z :=
  let '(_, a1, b) := t in (zzc_axis_a0 a1 b, a1, b).

(* The axis point of the row beats the member, unless the member is on the axis *)
Definition zzc_axis_beats_b (t : Z * Z * Z) : bool :=
  if Z.eqb (fst (fst t)) (zzc_axis_a0 (snd (fst t)) (snd t)) then true
  else zzQlt_bool (zzc_Lam51 (zzc_axis_point t)) (zzc_Lam51 t).

(* [unconditional about the recorded faces]  Every family member's row has its
   skeleton kink on the axis abscissa. *)
Theorem zzc_family6_row_axis_kink :
  zzc_bT (forallb (fun t => zzc_kink_a0_b (zzc_axis_point t)) zzc_family6).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional about the recorded faces]  The axis point beats every family
   member strictly, except the ZZ2020 point which is on the axis. *)
Theorem zzc_family6_row_axis_beats : zzc_bT (forallb zzc_axis_beats_b zzc_family6).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional about the recorded faces]  Bai: its ordinate is the
   b-direction kink minimum of its column. *)
Theorem zzc_bai_kink_b : zzc_bT (zzc_kink_b_b zzc_fam_bai).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional about the recorded faces]  Dip rows: the skeleton b-minimum
   sits on the axis ordinate b*, one step above the dip row. *)
Theorem zzc_dip_axis_kink_b :
  zzc_bT (andb (zzc_kink_b_b (15000%Z, 10000%Z, 17500%Z))
                       (zzc_kink_b_b (4952%Z, 3714%Z, 6190%Z))).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional about the recorded faces]  The first dip row is not a
   b-kink point of the skeleton. *)
Theorem zzc_dip_row1_not_b_kink : zzc_bF (zzc_kink_b_b zzc_fam_dip1).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional about the recorded faces]  The axis ordinate beats the dip
   row in the skeleton, both dip families. *)
Theorem zzc_dip_axis_below_rows :
  zzc_bT (andb (zzQlt_bool (zzc_Lam51 (15000%Z, 10000%Z, 17500%Z))
                                      (zzc_Lam51 zzc_fam_dip1))
                       (zzQlt_bool (zzc_Lam51 (4952%Z, 3714%Z, 6190%Z))
                                   (zzc_Lam51 zzc_fam_dip2))).
Proof. vm_compute. exact zz_id_refl. Qed.

(* ============================================================ *)
(*  Section 10.  Assumption audit. *)
(* ============================================================ *)

Print Assumptions zzc_on_axis_spec.
Print Assumptions zzc_cP_zero_iff.
Print Assumptions zzc_cP_eq_dev.
Print Assumptions zzc_on_axis_cP_zero.
Print Assumptions zzc_axis_boundary_b.
Print Assumptions zzc_axis_boundary_a0.
Print Assumptions zzc_axis_parity.
Print Assumptions zzc_axis_exists.
Print Assumptions zzc_axis_misses_odd.
Print Assumptions zzc_axis_b_odd.
Print Assumptions zzc_axis_b_even.
Print Assumptions zzc_axis_meets_ray.
Print Assumptions zzc_ray_even_meets.
Print Assumptions zzc_Lambda_step_left.
Print Assumptions zzc_Lambda_step_right.
Print Assumptions zzc_Lambda_step_b.
Print Assumptions zzc_step_up_lt.
Print Assumptions zzc_step_right_pos.
Print Assumptions zzc_right_chain.
Print Assumptions zzc_left_step.
Print Assumptions zzc_left_chain_lt.
Print Assumptions zzc_Lambda_valley_a0.
Print Assumptions zzc_step_b_inactive_neg.
Print Assumptions zzc_step_b_active_pos.
Print Assumptions zzc_ln5_rec_gt1.
Print Assumptions zzc_ln2_face_inactive.
Print Assumptions zzc_ln2_ln5_face_active.
Print Assumptions zzc_Lambda_valley_a0_faces.
Print Assumptions zzc_rows6_len.
Print Assumptions zzc_rows6_zero_dev_true.
Print Assumptions zzc_row1_zero_dev.
Print Assumptions zzc_row2_zero_dev.
Print Assumptions zzc_row3_zero_dev.
Print Assumptions zzc_row4_zero_dev.
Print Assumptions zzc_row5_zero_dev.
Print Assumptions zzc_row6_zero_dev.
Print Assumptions zzc_rows6_valley_hypothesis.
Print Assumptions zzc_bases4_len.
Print Assumptions zzc_bases4_on_axis.
Print Assumptions zzc_bases4_cP_zero.
Print Assumptions zzc_bases4_xy_on_axis.
Print Assumptions zzc_bases4_triples_match_xy.
Print Assumptions zzc_bases4_valley_hypothesis.
Print Assumptions zzc_family6_cP_zero.
Print Assumptions zzc_family6_on_axis_flags.
Print Assumptions zzc_zz_on_axis.
Print Assumptions zzc_bai_off_axis.
Print Assumptions zzc_zz_dev.
Print Assumptions zzc_bai_dev.
Print Assumptions zzc_dip_devs.
Print Assumptions zzc_sliver_devs.
Print Assumptions zzc_bai_a0_odd.
Print Assumptions zzc_bai_axis_b.
Print Assumptions zzc_dip_axis_b.
Print Assumptions zzc_dip_a0_even.
Print Assumptions zzc_sliver_axis_b.
Print Assumptions zzc_family6_valley_hypothesis.
Print Assumptions zzc_bai_ray_below_meet.
Print Assumptions zzc_rows6_kink_a0.
Print Assumptions zzc_bases4_kink_a0.
Print Assumptions zzc_bases4_kink_b.
Print Assumptions zzc_family6_row_axis_kink.
Print Assumptions zzc_family6_row_axis_beats.
Print Assumptions zzc_bai_kink_b.
Print Assumptions zzc_dip_axis_kink_b.
Print Assumptions zzc_dip_row1_not_b_kink.
Print Assumptions zzc_dip_axis_below_rows.
