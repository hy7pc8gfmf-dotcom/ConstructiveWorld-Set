(* ConstructiveWorld-Set -- Joint-channel band refinement and push-share curve faces (wave-mu-075). References. The module's own batch receipts; no external anchor claimed here.
*)

(** * piu_yband_joint_refine: pure Q/Z statement faces for the multi-scale joint
      balance refinement ladder and the in-band push-share curve.

    Mission.  Following wave-mu-074 [piu_yband_channels] (which pinned the Layer C
      joint balance bracket (3681/2500, 3682/2500) of width 1/2500 = 4e-4 and
      endpoint push shares ~45.2% / ~54.8%), this module carries the machine-measured
      multi-scale refinement and push-share curve faces of wave-mu-075 s3
      (battery [s3/yband_joint_refine.py] md5 c2ce86c3d086f788e33dc5dd7f2a6416,
      three byte-identical counted shots 7/8/9 md5 e53a82a1d49bf5f4080 5487c808302e4,
      raw receipt [s3/yband_joint_refine_raw.json] md5 7fd0567ff062c650ecd12520ae1f76fa,
      pre-registration [s3/prereg-yband-joint-refine.md] md5 a1562 2191f866c135e03ecde679d4700):
      - Section 1: pure Q-variable channel decomposition and push-share statements
        consuming the channel decomposition identity (reflection helpers, inverse
        positivity, unification of fraction-difference numerator with jbr_N_full,
        ablation deficit ordering, exact flip-point share identity via -N_skel,
        secant crossing-weight interpolation consuming J1, cross-multiplication
        difference identity, share bounds and monotonicity iff, scale-free
        Q-homogeneity, and fraction-difference sign equivalence);
      - Section 2: pure Z/Q grid-refinement and bisection theorems (unit-step width
        bound, 10^-4 grid resolution, strict midpoint narrowing, and dyadic doubling
        step-halving with exact endpoint preservation);
      - Section 3: machine-emitted closed-Q verification faces ([vm_compute] over
        [@zzId bool true]) and recursive curve-checker soundness covering the 5-scale
        refinement ladder R1..R5 (width 1/10000 down to 1/200000, 80x narrower than
        MU-074 and 20x finer than 10^-4), strict convexity drift of the implied
        crossing point across R1..R5, refined R5 endpoint push-share separation,
        recursive checker soundness, full 29-point in-band curve (strict Q
        monotonicity, exact complementarity == 1, all 28 slopes in (1/2, 3/2)),
        and 8-point bridge curve monotonicity and complementarity.

    Scope honesty (E-a anchor).  Every theorem here is a statement about recorded
      rational coordinates or pure Q/Z-variable algebra; NOTHING about the measure
      mu, the transcendental levels S/s/Lambda, or pi normality is stated, proved,
      or implied.  All law-face readings live in [s3/yband-joint-refine.md] tagged
      [PILOT-READING] or [CONJECTURE].

    Dependencies.  Stdlib [ZArith], [QArith.QArith], [QArith.Qfield], [Lia], [Lqa],
      [List]; the LIVE tree module [piu_zz_constants] (read-only consumption;
      md5 f242c67879bc683a040d11b7baf8a15d).  Zero dependency on any unmerged wave
      directory; zero identifier collision with [piu_yband_gap] or [piu_yband_channels].

    Constructivity.  Pure rational/integer arithmetic on Set carriers [Q] and [Z];
      numeric faces are [vm_compute] decisions of closed Q comparisons; Q-variable
      proofs use [ring], [field], [lra], and [lia]; Z-variable grid proofs use [lia]
      and [lra].  Zero Reals, zero classical logic, zero axiom, zero 承认式, zero
      Hypothesis, zero Conjecture, zero Variable, zero Parameter, zero Prop.

    Build.  Standalone against LIVE tree:
      cpu_guard.sh -Direct -- coqc.exe -Q <ConstructiveWorld_Live> "" piu_yband_joint_refine.v
      (exit 0; .vo header 43 6f 71 21 00 01 60 bc; coqchk 公理面: <none>;
      all 32 Print Assumptions lines below read Closed under the global context). *)

From Stdlib Require Import ZArith QArith.QArith QArith.Qfield Lia Lqa List.
Require Import piu_zz_constants.
Import ListNotations.
Open Scope Q_scope.

(* ============================================================ *)
(*  Section 0.  Machine-emitted rational coordinates (pure Q).   *)
(* ============================================================ *)

(* Recorded target bands (reading level, E-a). *)
Definition jbr_band_lo : Q := (147 # 100).
Definition jbr_band_hi : Q := (3 # 2).
Definition jbr_cons_lo : Q := (146 # 100).
Definition jbr_cons_hi : Q := (148 # 100).

(* MU-074 baseline joint bracket (width 1/2500 = 4e-4). *)
Definition jbr_r0_lo : Q := (3681 # 2500).
Definition jbr_r0_hi : Q := (1841 # 1250).

(* MU-075 multi-scale refinement ladder R1..R5. *)
Definition jbr_r1_lo : Q := (7363 # 5000).
Definition jbr_r1_hi : Q := (14727 # 10000).
Definition jbr_r2_lo : Q := (29453 # 20000).
Definition jbr_r2_hi : Q := (14727 # 10000).
Definition jbr_r3_lo : Q := (36817 # 25000).
Definition jbr_r3_hi : Q := (14727 # 10000).
Definition jbr_r4_lo : Q := (147269 # 100000).
Definition jbr_r4_hi : Q := (14727 # 10000).
Definition jbr_r5_lo : Q := (147269 # 100000).
Definition jbr_r5_hi : Q := (294539 # 200000).

(* Implied linear crossing coordinates y_star_lin (9-digit outward Q enclosures). *)
Definition jbr_r1_ys_lo : Q := (1472694907 # 1000000000).
Definition jbr_r1_ys_hi : Q := (368173727 # 250000000).
Definition jbr_r2_ys_lo : Q := (736347443 # 500000000).
Definition jbr_r2_ys_hi : Q := (1472694887 # 1000000000).
Definition jbr_r3_ys_lo : Q := (1472694837 # 1000000000).
Definition jbr_r3_ys_hi : Q := (736347419 # 500000000).
Definition jbr_r4_ys_lo : Q := (1472694823 # 1000000000).
Definition jbr_r4_ys_hi : Q := (184086853 # 125000000).
Definition jbr_r5_ys_lo : Q := (1472694807 # 1000000000).
Definition jbr_r5_ys_hi : Q := (184086851 # 125000000).

(* Crossing weights lam_star at R1 and R5 (9-digit outward Q enclosures). *)
Definition jbr_r1_lam_lo : Q := (14829277 # 15625000).
Definition jbr_r1_lam_hi : Q := (118634221 # 125000000).
Definition jbr_r5_lam_lo : Q := (240387967 # 250000000).
Definition jbr_r5_lam_hi : Q := (480781399 # 500000000).

(* Refined R5 endpoint push-share 9-digit outward Q enclosures. *)
Definition jbr_r5_lo_shS_lo : Q := (225952481 # 500000000).
Definition jbr_r5_lo_shS_hi : Q := (451904963 # 1000000000).
Definition jbr_r5_lo_shs_lo : Q := (548095037 # 1000000000).
Definition jbr_r5_lo_shs_hi : Q := (274047519 # 500000000).

Definition jbr_r5_hi_shS_lo : Q := (225953857 # 500000000).
Definition jbr_r5_hi_shS_hi : Q := (90381543 # 200000000).
Definition jbr_r5_hi_shs_lo : Q := (109618457 # 200000000).
Definition jbr_r5_hi_shs_hi : Q := (274046143 # 500000000).

(* Full 29-point in-band push-share curve: ((y, (shS_lo, shS_hi)), (shs_lo, shs_hi)). *)
Definition jbr_in_band_curve : list ((Q * (Q * Q)) * (Q * Q)) := [
      (((147 # 100), ((90073549 # 200000000), (225183873 # 500000000))), ((274816127 # 500000000), (109926451 # 200000000)));
      (((2941 # 2000), ((45064789 # 100000000), (450647891 # 1000000000))), ((549352109 # 1000000000), (54935211 # 100000000)));
      (((1471 # 1000), ((450938707 # 1000000000), (112734677 # 250000000))), ((137265323 # 250000000), (549061293 # 1000000000)));
      (((2943 # 2000), ((14100881 # 31250000), (451228193 # 1000000000))), ((548771807 # 1000000000), (17149119 # 31250000)));
      (((184 # 125), ((451517097 # 1000000000), (225758549 # 500000000))), ((274241451 # 500000000), (548482903 # 1000000000)));
      (((3681 # 2500), ((451744941 # 1000000000), (225872471 # 500000000))), ((274127529 # 500000000), (548255059 # 1000000000)));
      (((589 # 400), ((451799819 # 1000000000), (22589991 # 50000000))), ((27410009 # 50000000), (548200181 # 1000000000)));
      (((7363 # 5000), ((225927657 # 500000000), (90371063 # 200000000))), ((109628937 # 200000000), (274072343 # 500000000)));
      (((29453 # 20000), ((451882891 # 1000000000), (112970723 # 250000000))), ((137029277 # 250000000), (548117109 # 1000000000)));
      (((36817 # 25000), ((451899451 # 1000000000), (112974863 # 250000000))), ((137025137 # 250000000), (548100549 # 1000000000)));
      (((147269 # 100000), ((225952481 # 500000000), (451904963 # 1000000000))), ((548095037 # 1000000000), (274047519 # 500000000)));
      (((294539 # 200000), ((225953857 # 500000000), (90381543 # 200000000))), ((109618457 # 200000000), (274046143 # 500000000)));
      (((14727 # 10000), ((225955233 # 500000000), (451910467 # 1000000000))), ((548089533 # 1000000000), (274044767 # 500000000)));
      (((1841 # 1250), ((451965983 # 1000000000), (14123937 # 31250000))), ((17126063 # 31250000), (548034017 # 1000000000)));
      (((1473 # 1000), ((2825481 # 6250000), (452076961 # 1000000000))), ((547923039 # 1000000000), (3424519 # 6250000)));
      (((737 # 500), ((452642323 # 1000000000), (113160581 # 250000000))), ((136839419 # 250000000), (547357677 # 1000000000)));
      (((59 # 40), ((226627183 # 500000000), (453254367 # 1000000000))), ((546745633 # 1000000000), (273372817 # 500000000)));
      (((369 # 250), ((453836193 # 1000000000), (226918097 # 500000000))), ((273081903 # 500000000), (546163807 # 1000000000)));
      (((1477 # 1000), ((113606943 # 250000000), (454427773 # 1000000000))), ((545572227 # 1000000000), (136393057 # 250000000)));
      (((739 # 500), ((227502953 # 500000000), (455005907 # 1000000000))), ((544994093 # 1000000000), (272497047 # 500000000)));
      (((1479 # 1000), ((455612619 # 1000000000), (22780631 # 50000000))), ((27219369 # 50000000), (544387381 # 1000000000)));
      (((37 # 25), ((28513311 # 62500000), (456212977 # 1000000000))), ((543787023 # 1000000000), (33986689 # 62500000)));
      (((297 # 200), ((9185647 # 20000000), (459282351 # 1000000000))), ((540717649 # 1000000000), (10814353 # 20000000)));
      (((149 # 100), ((23124701 # 50000000), (462494021 # 1000000000))), ((537505979 # 1000000000), (26875299 # 50000000)));
      (((299 # 200), ((465938423 # 1000000000), (58242303 # 125000000))), ((66757697 # 125000000), (534061577 # 1000000000)));
      (((749 # 500), ((468222559 # 1000000000), (2926391 # 6250000))), ((3323609 # 6250000), (531777441 # 1000000000)));
      (((1499 # 1000), ((234532373 # 500000000), (469064747 # 1000000000))), ((530935253 # 1000000000), (265467627 # 500000000)));
      (((2999 # 2000), ((93904029 # 200000000), (234760073 # 500000000))), ((265239927 # 500000000), (106095971 # 200000000)));
      (((14999 # 10000), ((5874049 # 12500000), (469923921 # 1000000000))), ((530076079 # 1000000000), (6625951 # 12500000)))
].

(* Context bridge curve (8 points below 147/100 connecting skeleton flip to band left edge). *)
Definition jbr_bridge_curve : list ((Q * (Q * Q)) * (Q * Q)) := [
      (((709 # 500), ((423221371 # 1000000000), (105805343 # 250000000))), ((144194657 # 250000000), (576778629 # 1000000000)));
      (((57 # 40), ((106520561 # 250000000), (85216449 # 200000000))), ((114783551 # 200000000), (143479439 # 250000000)));
      (((287 # 200), ((431350023 # 1000000000), (53918753 # 125000000))), ((71081247 # 125000000), (568649977 # 1000000000)));
      (((904 # 625), ((437488653 # 1000000000), (218744327 # 500000000))), ((281255673 # 500000000), (562511347 # 1000000000)));
      (((29 # 20), ((219723809 # 500000000), (439447619 # 1000000000))), ((560552381 # 1000000000), (280276191 # 500000000)));
      (((1817 # 1250), ((55145933 # 125000000), (88233493 # 200000000))), ((111766507 # 200000000), (69854067 # 125000000)));
      (((73 # 50), ((55598147 # 125000000), (444785177 # 1000000000))), ((555214823 # 1000000000), (69401853 # 125000000)));
      (((293 # 200), ((111885037 # 250000000), (447540149 # 1000000000))), ((552459851 # 1000000000), (138114963 # 250000000)))
].

(* ============================================================ *)
(*  Section 1.  Pure Q-variable channel decomposition & curve    *)
(*             algebra (consuming the decomposition identity).   *)
(* ============================================================ *)

Definition jbr_N_skel (P Qv dL : Q) : Q := (P + Qv) * dL.
Definition jbr_N_S (P Qv dS dL : Q) : Q := Qv * dS + (P + Qv) * dL.
Definition jbr_N_s (P Qv ds dL : Q) : Q := - (P * ds) + (P + Qv) * dL.
Definition jbr_N_full (P Qv dS ds dL : Q) : Q := (Qv * dS - P * ds) + (P + Qv) * dL.

(* Fraction-difference numerator carrier (unifying MU-072 and MU-074 shapes). *)
Definition jbr_diff_num (P Qv dS ds dL : Q) : Q :=
  ((P + dS + dL) * Qv - P * (Qv + ds - dL)).

Definition jbr_share_S (tS ts : Q) : Q := tS / (tS + ts).
Definition jbr_share_s (tS ts : Q) : Q := ts / (tS + ts).

(* [unconditional]  Boolean reflection of zzQlt_bool and Qeq_bool into Qlt and Qeq. *)
Theorem jbr_qlt_bool_true : forall x y : Q, zzQlt_bool x y = true -> x < y.
Proof.
  intros x y H.
  unfold zzQlt_bool in H.
  apply Z.ltb_lt in H.
  unfold Qlt.
  exact H.
Qed.

Theorem jbr_qeq_bool_true : forall x y : Q, Qeq_bool x y = true -> x == y.
Proof.
  intros x y H.
  apply Qeq_bool_iff. exact H.
Qed.

Theorem jbr_qeq_sym : forall x y : Q, x == y -> y == x.
Proof.
  intros x y H. unfold Qeq in *. symmetry. exact H.
Qed.

(* [unconditional]  Multiplicative inverse of a strictly positive rational is positive. *)
Theorem jbr_pos_inv_pos : forall x : Q, 0 < x -> 0 < / x.
Proof.
  intros x Hx.
  assert (Hu : x * / x == 1) by (apply Qmult_inv_r; lra).
  destruct (Qlt_le_dec 0 (/ x)) as [Hp | Hn].
  - exact Hp.
  - exfalso.
    assert (Hz : 0 <= x) by lra.
    assert (Hle : / x * x <= 0 * x) by (apply Qmult_le_compat_r; assumption).
    rewrite Qmult_comm, Hu, Qmult_0_l in Hle. lra.
Qed.

Theorem jbr_pos_inv_nonneg : forall x : Q, 0 < x -> 0 <= / x.
Proof.
  intros x Hx.
  apply Qlt_le_weak.
  apply jbr_pos_inv_pos.
  exact Hx.
Qed.

(* [unconditional]  Exact right-cancellation helpers for Q division and inverse. *)
Theorem jbr_div_mul_cancel : forall a b : Q, ~ (b == 0) -> (a / b) * b == a.
Proof.
  intros a b Hb. unfold Qdiv.
  rewrite <- Qmult_assoc, (Qmult_comm (/ b)), Qmult_inv_r, Qmult_1_r by exact Hb.
  reflexivity.
Qed.

Theorem jbr_mul_div_cancel : forall a b : Q, ~ (b == 0) -> a * / b * b == a.
Proof.
  intros a b Hb.
  rewrite <- Qmult_assoc, (Qmult_comm (/ b)), Qmult_inv_r, Qmult_1_r by exact Hb.
  reflexivity.
Qed.

(* [unconditional]  Order transfer helpers across Qeq. *)
Theorem jbr_lt_eq_trans : forall x y z : Q, x < y -> y == z -> x < z.
Proof.
  intros x y z Hlt Heq.
  assert (Hdz : (0 < QDen z)%Z) by (pose proof (Qden z); lia).
  assert (Hdy : (0 < QDen y)%Z) by (pose proof (Qden y); lia).
  unfold Qlt, Qeq in *.
  assert (Hgoal : (Qnum x * QDen z * QDen y < Qnum z * QDen x * QDen y)%Z).
  { assert (H1 : (Qnum x * QDen y * QDen z < Qnum y * QDen x * QDen z)%Z)
      by (apply (proj1 (Z.mul_lt_mono_pos_r _ _ _ Hdz)); exact Hlt).
    assert (E1 : (Qnum x * QDen y * QDen z = Qnum x * QDen z * QDen y)%Z) by ring.
    assert (E2 : (Qnum y * QDen x * QDen z = Qnum z * QDen x * QDen y)%Z).
    { transitivity (Qnum y * QDen z * QDen x)%Z; [ring | rewrite Heq; ring]. }
    rewrite E1, E2 in H1. exact H1. }
  apply (proj2 (Z.mul_lt_mono_pos_r (QDen y) _ _ Hdy)) in Hgoal. exact Hgoal.
Qed.

Theorem jbr_eq_lt_trans : forall x y z : Q, x == y -> y < z -> x < z.
Proof.
  intros x y z Heq Hlt.
  assert (Hdx : (0 < QDen x)%Z) by (pose proof (Qden x); lia).
  assert (Hdy : (0 < QDen y)%Z) by (pose proof (Qden y); lia).
  unfold Qlt, Qeq in *.
  assert (Hgoal : (Qnum x * QDen z * QDen y < Qnum z * QDen x * QDen y)%Z).
  { assert (H1a : (Qnum y * QDen z * QDen x < Qnum z * QDen y * QDen x)%Z)
      by (apply (proj1 (Z.mul_lt_mono_pos_r (QDen x) _ _ Hdx)); exact Hlt).
    assert (E0 : (Qnum z * QDen y * QDen x = Qnum z * QDen x * QDen y)%Z) by ring.
    assert (H1 : (Qnum y * QDen z * QDen x < Qnum z * QDen x * QDen y)%Z)
      by (rewrite E0 in H1a; exact H1a).
    assert (E1 : (Qnum x * QDen z * QDen y = Qnum y * QDen z * QDen x)%Z).
    { transitivity (Qnum x * QDen y * QDen z)%Z; [ring | rewrite Heq; ring]. }
    rewrite <- E1 in H1. exact H1. }
  apply (proj2 (Z.mul_lt_mono_pos_r (QDen y) _ _ Hdy)) in Hgoal. exact Hgoal.
Qed.

Theorem jbr_lt_of_sub_pos : forall a b c : Q, a - b == c -> 0 < c -> b < a.
Proof.
  intros a b c He Hc.
  assert (H1 : b < b + c) by lra.
  assert (H2 : b + c == a) by lra.
  exact (jbr_lt_eq_trans _ _ _ H1 H2).
Qed.

Theorem jbr_sub_diff_lt : forall a1 b1 c1 a2 b2 c2 : Q,
  a1 == a2 -> a1 - b1 == c1 -> a2 - b2 == c2 -> (b2 < b1 <-> c1 < c2).
Proof.
  intros a1 b1 c1 a2 b2 c2 Ha H1 H2.
  assert (He : a2 - b1 == a1 - b1) by lra.
  assert (He' : a1 - b1 == a2 - b1) by lra.
  assert (H1' : c1 == a1 - b1) by lra.
  assert (H2' : c2 == a2 - b2) by lra.
  split; intro H.
  - assert (Hs : a2 - b1 < a2 - b2) by lra.
    assert (Hlt : a1 - b1 < a2 - b2) by (apply (jbr_eq_lt_trans _ _ _ He' Hs)).
    assert (Hlt2 : c1 < a2 - b2) by (apply (jbr_eq_lt_trans _ _ _ H1' Hlt)).
    apply (jbr_lt_eq_trans _ _ _ Hlt2 H2).
  - assert (Hlt1 : c1 < a2 - b2) by (apply (jbr_lt_eq_trans _ _ _ H H2')).
    assert (Hlt2 : a1 - b1 < a2 - b2) by (apply (jbr_eq_lt_trans _ _ _ H1 Hlt1)).
    assert (Hs : a2 - b1 < a2 - b2) by (apply (jbr_eq_lt_trans _ _ _ He Hlt2)).
    lra.
Qed.

Theorem jbr_lt_compat_eq : forall x1 x2 y1 y2 : Q,
  x1 == x2 -> y1 == y2 -> (x1 < y1 <-> x2 < y2).
Proof.
  intros x1 x2 y1 y2 Hx Hy.
  assert (Hx' : x2 == x1) by lra.
  assert (Hy' : y2 == y1) by lra.
  split; intro H.
  - assert (H1 : x2 < y1) by (apply (jbr_eq_lt_trans _ _ _ Hx' H)).
    apply (jbr_lt_eq_trans _ _ _ H1 Hy).
  - assert (H1 : x1 < y2) by (apply (jbr_eq_lt_trans _ _ _ Hx H)).
    apply (jbr_lt_eq_trans _ _ _ H1 Hy').
Qed.

Theorem jbr_div_lt_cancel_pos : forall a b d : Q,
  0 < d -> (a / d < b / d <-> a < b).
Proof.
  intros a b d Hd.
  assert (Hnz : ~ (d == 0)) by lra.
  assert (Hz : 0 < / d) by (apply jbr_pos_inv_pos; exact Hd).
  unfold Qdiv. split; intro H.
  - assert (Hm : a * / d * d < b * / d * d) by (apply Qmult_lt_compat_r; [exact Hd | exact H]).
    rewrite !jbr_mul_div_cancel in Hm by exact Hnz. exact Hm.
  - apply Qmult_lt_compat_r; [exact Hz | exact H].
Qed.

Theorem jbr_div_lt_cancel_nz : forall a b d : Q,
  ~ (d == 0) ->
  ((0 < d -> (a / d < b / d <-> a < b)) /\
   (d < 0 -> (a / d < b / d <-> b < a)) /\
   (a / d == b / d -> a == b)).
Proof.
  intros a b d Hnz.
  assert (Hinv_nz : forall x : Q, ~ (x == 0) -> ~ (/ x == 0)).
  { intros x Hx H0.
    assert (Hu : x * / x == 1) by (apply Qmult_inv_r; exact Hx).
    assert (Hz : x * / x == 0) by (transitivity (x * 0); [rewrite H0; reflexivity | ring]).
    assert (H10 : 1 == 0) by lra.
    unfold Qeq in H10. simpl in H10. lia. }
  assert (Heq_cancel : forall x y : Q, x / d == y / d -> x == y).
  { intros x y Heq. unfold Qdiv in Heq.
    assert (Hm : x * / d * d == y * / d * d) by (rewrite Heq; reflexivity).
    rewrite !jbr_mul_div_cancel in Hm by exact Hnz. exact Hm. }
  assert (Hopp_lt : forall x y : Q, x < y -> - y < - x).
  { intros x y Hxy.
    assert (Hs1 : x + - x < y + - x) by exact (proj2 (Qplus_lt_l _ _ _) Hxy).
    assert (Hs : (x + - x) + - y < (y + - x) + - y)
      by exact (proj2 (Qplus_lt_l (x + - x) (y + - x) (- y)) Hs1).
    assert (Hl : - y == (x + - x) + - y) by ring.
    assert (Hr : (y + - x) + - y == - x) by ring.
    exact (jbr_lt_eq_trans _ _ _ (jbr_eq_lt_trans _ _ _ Hl Hs) Hr). }
  split; [| split].
  - intro Hpos. exact (jbr_div_lt_cancel_pos a b d Hpos).
  - intro Hneg.
    assert (Hinv_neg : / d < 0).
    { destruct (Qlt_le_dec (/ d) 0) as [Hlt | Hge].
      - exact Hlt.
      - exfalso.
        destruct (proj1 (Qle_lteq _ _) Hge) as [Hgt | Heq].
        + assert (Hm : d * / d < 0 * / d) by (apply Qmult_lt_compat_r; [exact Hgt | exact Hneg]).
          rewrite Qmult_0_l in Hm.
          assert (Hu : d * / d == 1) by (apply Qmult_inv_r; exact Hnz).
          assert (Hu' : 1 == d * / d) by (apply jbr_qeq_sym; exact Hu).
          pose proof (jbr_eq_lt_trans 1 (d * / d) 0 Hu' Hm) as H1lt0.
          change (1 * 1 < 0 * 1)%Z in H1lt0. lia.
        + assert (H0 : / d == 0) by exact (jbr_qeq_sym 0 (/ d) Heq).
          exact (Hinv_nz d Hnz H0). }
    assert (Hpos_ni : 0 < - / d).
    { assert (Hs : / d + - / d < 0 + - / d) by exact (proj2 (Qplus_lt_l (/ d) 0 (- / d)) Hinv_neg).
      assert (Hl : 0 == / d + - / d) by ring.
      assert (Hr : 0 + - / d == - / d) by ring.
      exact (jbr_lt_eq_trans _ _ _ (jbr_eq_lt_trans _ _ _ Hl Hs) Hr). }
    assert (Hflip : forall x y : Q, x < y -> y * / d < x * / d).
    { intros x y Hxy.
      assert (H1 : - y < - x) by (apply Hopp_lt; exact Hxy).
      assert (Hs : - y + - (- y) < - x + - (- y)) by exact (proj2 (Qplus_lt_l (- y) (- x) (- (- y))) H1).
      assert (Hl : 0 == - y + - (- y)) by ring.
      assert (H0lt : 0 < - x + - (- y))
        by exact (jbr_eq_lt_trans 0 (- y + - (- y)) (- x + - (- y)) Hl Hs).
      assert (Hr : - x + - (- y) == - x - - y) by ring.
      assert (Hdiff : 0 < - x - - y)
        by exact (jbr_lt_eq_trans 0 (- x + - (- y)) (- x - - y) H0lt Hr).
      assert (Hprod : 0 < (- x - - y) * (- / d))
        by (apply Qmult_lt_0_compat; [exact Hdiff | exact Hpos_ni]).
      assert (Heq : (- x - - y) * (- / d) == x * / d - y * / d) by ring.
      assert (Hpos : 0 < x * / d - y * / d)
        by exact (jbr_lt_eq_trans 0 ((- x - - y) * (- / d)) (x * / d - y * / d) Hprod Heq).
      lra. }
    unfold Qdiv. split; intro H.
    + destruct (Qlt_le_dec b a) as [Hba | Hab].
      * exact Hba.
      * exfalso.
        destruct (proj1 (Qle_lteq _ _) Hab) as [Hab_lt | Hab_eq].
        -- pose proof (Hflip a b Hab_lt) as Hba_d.
           assert (Hbad : b * / d < b * / d) by (exact (Qlt_trans _ _ _ Hba_d H)).
           exact (Qlt_irrefl _ Hbad).
        -- assert (Heq_d : a * / d == b * / d)
             by (apply Qmult_comp; [exact Hab_eq | reflexivity]).
           assert (Heq_d' : b * / d == a * / d) by (apply jbr_qeq_sym; exact Heq_d).
           assert (Hbad : b * / d < b * / d)
             by exact (jbr_eq_lt_trans (b * / d) (a * / d) (b * / d) Heq_d' H).
           exact (Qlt_irrefl _ Hbad).
    + exact (Hflip b a H).
  - intro Heq. exact (Heq_cancel a b Heq).
Qed.

(* [unconditional]  Exact channel decomposition identity and unification with
   the fraction-difference numerator. *)
Theorem jbr_channel_decomp_and_unification :
  forall P Qv dS ds dL : Q,
    jbr_diff_num P Qv dS ds dL == jbr_N_full P Qv dS ds dL /\
    jbr_N_full P Qv dS ds dL == jbr_N_skel P Qv dL + Qv * dS - P * ds /\
    jbr_N_full P Qv dS ds dL - jbr_N_skel P Qv dL == Qv * dS - P * ds /\
    jbr_N_full P Qv dS ds dL - jbr_N_S P Qv dS dL == - (P * ds) /\
    jbr_N_full P Qv dS ds dL - jbr_N_s P Qv ds dL == Qv * dS.
Proof.
  intros P Qv dS ds dL.
  repeat split; unfold jbr_diff_num, jbr_N_full, jbr_N_skel, jbr_N_S, jbr_N_s; ring.
Qed.

(* [unconditional]  Single-channel ablation deficit ordering consuming the channel
   decomposition identity: when both pushes are strictly positive, dropping either
   channel lowers the balance strictly below jbr_N_full while staying strictly above
   jbr_N_skel, and jbr_N_s < jbr_N_S iff -(P*ds) < Qv*dS fails (i.e. Qv*dS < -(P*ds)). *)
Theorem jbr_ablation_deficit_via_decomp :
  forall P Qv dS ds dL : Q,
    0 < Qv * dS ->
    0 < - (P * ds) ->
    jbr_N_skel P Qv dL < jbr_N_S P Qv dS dL /\
    jbr_N_S P Qv dS dL < jbr_N_full P Qv dS ds dL /\
    jbr_N_skel P Qv dL < jbr_N_s P Qv ds dL /\
    jbr_N_s P Qv ds dL < jbr_N_full P Qv dS ds dL /\
    (jbr_N_s P Qv ds dL < jbr_N_S P Qv dS dL <-> - (P * ds) < Qv * dS).
Proof.
  intros P Qv dS ds dL HS Hs.
  destruct (jbr_channel_decomp_and_unification P Qv dS ds dL) as [_ [Hfull [Hsk [HNS HNs]]]].
  repeat split.
  - unfold jbr_N_S, jbr_N_skel. lra.
  - exact (jbr_lt_of_sub_pos _ _ _ HNS Hs).
  - unfold jbr_N_s, jbr_N_skel. lra.
  - exact (jbr_lt_of_sub_pos _ _ _ HNs HS).
  - exact (proj1 (jbr_sub_diff_lt _ _ _ _ _ _ (Qeq_refl _) HNS HNs)).
  - exact (proj2 (jbr_sub_diff_lt _ _ _ _ _ _ (Qeq_refl _) HNS HNs)).
Qed.

(* [unconditional]  Exact flip-point push-share identity consuming the channel
   decomposition identity: at jbr_N_full == 0 with opposing skeleton (jbr_N_skel < 0)
   and nonzero combined push, the combined push equals -jbr_N_skel > 0, so each
   share equals its push divided by -jbr_N_skel, shares sum to 1, and
   share_S < share_s iff Qv*dS < -(P*ds). *)
Theorem jbr_flip_point_share_via_decomp :
  forall P Qv dS ds dL : Q,
    jbr_N_full P Qv dS ds dL == 0 ->
    jbr_N_skel P Qv dL < 0 ->
    ~ (Qv * dS - P * ds == 0) ->
    Qv * dS - P * ds == - jbr_N_skel P Qv dL /\
    jbr_share_S (Qv * dS) (- (P * ds)) == (Qv * dS) / (- jbr_N_skel P Qv dL) /\
    jbr_share_s (Qv * dS) (- (P * ds)) == (- (P * ds)) / (- jbr_N_skel P Qv dL) /\
    jbr_share_S (Qv * dS) (- (P * ds)) + jbr_share_s (Qv * dS) (- (P * ds)) == 1 /\
    (jbr_share_S (Qv * dS) (- (P * ds)) < jbr_share_s (Qv * dS) (- (P * ds)) <-> Qv * dS < - (P * ds)).
Proof.
  intros P Qv dS ds dL Hz Hsk_neg Hnz.
  destruct (jbr_channel_decomp_and_unification P Qv dS ds dL) as [_ [Hfull [Hsk _]]].
  assert (Hsum : Qv * dS + - (P * ds) == - jbr_N_skel P Qv dL).
  { unfold jbr_N_skel in *. lra. }
  assert (Hsum_eq : Qv * dS + - (P * ds) == Qv * dS - P * ds) by ring.
  assert (Hnz2 : ~ (Qv * dS + - (P * ds) == 0)).
  { intro Hc. apply Hnz. lra. }
  assert (Hskpos : 0 < - jbr_N_skel P Qv dL) by lra.
  assert (HshS : jbr_share_S (Qv * dS) (- (P * ds)) == (Qv * dS) / (- jbr_N_skel P Qv dL)).
  { unfold jbr_share_S. rewrite Hsum. reflexivity. }
  assert (Hshs : jbr_share_s (Qv * dS) (- (P * ds)) == (- (P * ds)) / (- jbr_N_skel P Qv dL)).
  { unfold jbr_share_s. rewrite Hsum. reflexivity. }
  assert (Hcomp : jbr_share_S (Qv * dS) (- (P * ds)) + jbr_share_s (Qv * dS) (- (P * ds)) == 1).
  { unfold jbr_share_S, jbr_share_s. field. exact Hnz2. }
  pose proof (jbr_div_lt_cancel_pos (Qv * dS) (- (P * ds)) (- jbr_N_skel P Qv dL) Hskpos) as [Hdf Hdb].
  destruct (jbr_lt_compat_eq _ _ _ _ HshS Hshs) as [Hcf Hcb].
  repeat split.
  - transitivity (Qv * dS + - (P * ds)); [ring | exact Hsum].
  - exact HshS.
  - exact Hshs.
  - exact Hcomp.
  - intro H. apply Hdf. apply Hcf. exact H.
  - intro H. apply Hcb. apply Hdb. exact H.
Qed.

(* [unconditional]  Secant crossing-weight interpolation theorem consuming the channel
   decomposition identity across any refined sign-flip bracket (y1, y2). *)
Theorem jbr_secant_crossing_consumes_decomp :
  forall y1 y2 P1 Q1 dS1 ds1 dL1 P2 Q2 dS2 ds2 dL2 : Q,
    y1 < y2 ->
    0 < jbr_N_full P1 Q1 dS1 ds1 dL1 ->
    jbr_N_full P2 Q2 dS2 ds2 dL2 < 0 ->
    let N1 := jbr_N_full P1 Q1 dS1 ds1 dL1 in
    let N2 := jbr_N_full P2 Q2 dS2 ds2 dL2 in
    let lam := N1 / (N1 - N2) in
    0 < lam /\
    lam < 1 /\
    (1 - lam) * N1 + lam * N2 == 0 /\
    ((1 - lam) * (Q1 * dS1) + lam * (Q2 * dS2)) +
    ((1 - lam) * (- (P1 * ds1)) + lam * (- (P2 * ds2))) ==
    - ((1 - lam) * jbr_N_skel P1 Q1 dL1 + lam * jbr_N_skel P2 Q2 dL2) /\
    y1 < y1 + lam * (y2 - y1) /\
    y1 + lam * (y2 - y1) < y2 /\
    y1 + lam * (y2 - y1) == (N1 * y2 - N2 * y1) / (N1 - N2).
Proof.
  intros y1 y2 P1 Q1 dS1 ds1 dL1 P2 Q2 dS2 ds2 dL2 Hy H1 H2.
  cbv zeta.
  set (N1 := jbr_N_full P1 Q1 dS1 ds1 dL1) in *.
  set (N2 := jbr_N_full P2 Q2 dS2 ds2 dL2) in *.
  set (lam := N1 / (N1 - N2)).
  assert (Hden : 0 < N1 - N2) by lra.
  assert (Hnz : ~ (N1 - N2 == 0)) by lra.
  assert (Hinv : 0 < / (N1 - N2)) by (apply jbr_pos_inv_pos; exact Hden).
  assert (Hlam_eq : lam == N1 * / (N1 - N2)) by (unfold lam, Qdiv; reflexivity).
  assert (Hlam_pos : 0 < lam).
  { rewrite Hlam_eq.
    assert (Hm : 0 * / (N1 - N2) < N1 * / (N1 - N2)) by (apply Qmult_lt_compat_r; lra).
    rewrite Qmult_0_l in Hm. exact Hm. }
  assert (Hlam_lt1 : lam < 1).
  { rewrite Hlam_eq.
    assert (Hu : (N1 - N2) * / (N1 - N2) == 1) by (apply Qmult_inv_r; lra).
    assert (Hm : N1 * / (N1 - N2) < (N1 - N2) * / (N1 - N2)) by (apply Qmult_lt_compat_r; lra).
    rewrite Hu in Hm. lra. }
  assert (Hzero : (1 - lam) * N1 + lam * N2 == 0).
  { unfold lam, Qdiv. field. exact Hnz. }
  assert (Hdecomp : ((1 - lam) * (Q1 * dS1) + lam * (Q2 * dS2)) +
                    ((1 - lam) * (- (P1 * ds1)) + lam * (- (P2 * ds2))) ==
                    - ((1 - lam) * jbr_N_skel P1 Q1 dL1 + lam * jbr_N_skel P2 Q2 dL2)).
  { destruct (jbr_channel_decomp_and_unification P1 Q1 dS1 ds1 dL1) as [_ [Hf1 _]].
    destruct (jbr_channel_decomp_and_unification P2 Q2 dS2 ds2 dL2) as [_ [Hf2 _]].
    assert (Hbal : ((1 - lam) * (Q1 * dS1) + lam * (Q2 * dS2)) +
                   ((1 - lam) * (- (P1 * ds1)) + lam * (- (P2 * ds2))) +
                   ((1 - lam) * jbr_N_skel P1 Q1 dL1 + lam * jbr_N_skel P2 Q2 dL2) ==
                   (1 - lam) * N1 + lam * N2).
    { unfold N1, N2, jbr_N_full, jbr_N_skel. ring. }
    lra. }
  assert (Hylin_alt : y1 + lam * (y2 - y1) == (N1 * y2 - N2 * y1) / (N1 - N2)).
  { unfold lam, Qdiv. field. exact Hnz. }
  repeat split.
  - exact Hlam_pos.
  - exact Hlam_lt1.
  - exact Hzero.
  - exact Hdecomp.
  - assert (Hdy : 0 < y2 - y1) by lra.
    assert (Hm : 0 * (y2 - y1) < lam * (y2 - y1)) by (apply Qmult_lt_compat_r; lra).
    lra.
  - assert (Hdy : 0 < y2 - y1) by lra.
    assert (Hm : lam * (y2 - y1) < 1 * (y2 - y1)) by (apply Qmult_lt_compat_r; lra).
    lra.
  - exact Hylin_alt.
Qed.

(* [unconditional]  Exact cross-multiplication difference identity for push shares. *)
Theorem jbr_share_diff_ident :
  forall tS1 ts1 tS2 ts2 : Q,
    ~ (tS1 + ts1 == 0) ->
    ~ (tS2 + ts2 == 0) ->
    jbr_share_S tS2 ts2 - jbr_share_S tS1 ts1 ==
    (tS2 * ts1 - tS1 * ts2) / ((tS1 + ts1) * (tS2 + ts2)).
Proof.
  intros tS1 ts1 tS2 ts2 H1 H2.
  unfold jbr_share_S.
  field. split; assumption.
Qed.

(* [unconditional]  Push-share strict bounds, complementarity, division-free
   cross-multiplication monotonicity iff, and complementary shift symmetry. *)
Theorem jbr_share_bounds_and_cross_mul_mono :
  (forall tS ts : Q,
      0 < tS -> 0 < ts ->
      0 < jbr_share_S tS ts /\
      jbr_share_S tS ts < 1 /\
      0 < jbr_share_s tS ts /\
      jbr_share_s tS ts < 1 /\
      jbr_share_S tS ts + jbr_share_s tS ts == 1) /\
  (forall tS1 ts1 tS2 ts2 : Q,
      0 < tS1 -> 0 < ts1 -> 0 < tS2 -> 0 < ts2 ->
      (jbr_share_S tS1 ts1 < jbr_share_S tS2 ts2 <-> tS1 * ts2 < tS2 * ts1)) /\
  (forall tS1 ts1 tS2 ts2 : Q,
      0 < tS1 -> 0 < ts1 -> 0 < tS2 -> 0 < ts2 ->
      tS1 * ts2 < tS2 * ts1 ->
      jbr_share_s tS2 ts2 < jbr_share_s tS1 ts1 /\
      jbr_share_s tS1 ts1 - jbr_share_s tS2 ts2 == jbr_share_S tS2 ts2 - jbr_share_S tS1 ts1).
Proof.
  repeat split.
  - assert (Hsum : 0 < tS + ts) by lra.
    assert (Hinv : 0 < / (tS + ts)) by (apply jbr_pos_inv_pos; exact Hsum).
    unfold jbr_share_S, Qdiv.
    assert (Hm : 0 * / (tS + ts) < tS * / (tS + ts)) by (apply Qmult_lt_compat_r; [exact Hinv | lra]).
    rewrite Qmult_0_l in Hm. exact Hm.
  - assert (Hsum : 0 < tS + ts) by lra.
    assert (Hinv : 0 < / (tS + ts)) by (apply jbr_pos_inv_pos; exact Hsum).
    assert (Hu : (tS + ts) * / (tS + ts) == 1) by (apply Qmult_inv_r; lra).
    unfold jbr_share_S, Qdiv.
    assert (Hm : tS * / (tS + ts) < (tS + ts) * / (tS + ts))
      by (apply Qmult_lt_compat_r; [exact Hinv | lra]).
    exact (jbr_lt_eq_trans (tS * / (tS + ts)) ((tS + ts) * / (tS + ts)) 1 Hm Hu).
  - assert (Hsum : 0 < tS + ts) by lra.
    assert (Hinv : 0 < / (tS + ts)) by (apply jbr_pos_inv_pos; exact Hsum).
    unfold jbr_share_s, Qdiv.
    assert (Hm : 0 * / (tS + ts) < ts * / (tS + ts)) by (apply Qmult_lt_compat_r; [exact Hinv | lra]).
    rewrite Qmult_0_l in Hm. exact Hm.
  - assert (Hsum : 0 < tS + ts) by lra.
    assert (Hinv : 0 < / (tS + ts)) by (apply jbr_pos_inv_pos; exact Hsum).
    assert (Hu : (tS + ts) * / (tS + ts) == 1) by (apply Qmult_inv_r; lra).
    unfold jbr_share_s, Qdiv.
    assert (Hm : ts * / (tS + ts) < (tS + ts) * / (tS + ts))
      by (apply Qmult_lt_compat_r; [exact Hinv | lra]).
    exact (jbr_lt_eq_trans (ts * / (tS + ts)) ((tS + ts) * / (tS + ts)) 1 Hm Hu).
  - unfold jbr_share_S, jbr_share_s.
    assert (Hnz : ~ (tS + ts == 0)) by lra.
    field. exact Hnz.
  - assert (Hsum1 : 0 < tS1 + ts1) by lra.
    assert (Hsum2 : 0 < tS2 + ts2) by lra.
    assert (Hprod : 0 < (tS1 + ts1) * (tS2 + ts2)) by (apply Qmult_lt_0_compat; assumption).
    assert (Hinv : 0 < / ((tS1 + ts1) * (tS2 + ts2))) by (apply jbr_pos_inv_pos; exact Hprod).
    assert (Hnz1 : ~ (tS1 + ts1 == 0)) by lra.
    assert (Hnz2 : ~ (tS2 + ts2 == 0)) by lra.
    pose proof (jbr_share_diff_ident tS1 ts1 tS2 ts2 Hnz1 Hnz2) as Hdiff.
    assert (Hnzprod : ~ ((tS1 + ts1) * (tS2 + ts2) == 0)) by lra.
    intro Hlt.
    assert (Hsub : 0 < jbr_share_S tS2 ts2 - jbr_share_S tS1 ts1) by lra.
    assert (Hsub2 : 0 < (tS2 * ts1 - tS1 * ts2) / ((tS1 + ts1) * (tS2 + ts2))) by lra.
    unfold Qdiv in Hsub2.
    pose proof (Qmult_lt_compat_r 0 ((tS2 * ts1 - tS1 * ts2) * / ((tS1 + ts1) * (tS2 + ts2))) ((tS1 + ts1) * (tS2 + ts2)) Hprod Hsub2) as Hmul.
    rewrite !jbr_mul_div_cancel in Hmul by exact Hnzprod.
    lra.
  - assert (Hsum1 : 0 < tS1 + ts1) by lra.
    assert (Hsum2 : 0 < tS2 + ts2) by lra.
    assert (Hprod : 0 < (tS1 + ts1) * (tS2 + ts2)) by (apply Qmult_lt_0_compat; assumption).
    assert (Hinv : 0 < / ((tS1 + ts1) * (tS2 + ts2))) by (apply jbr_pos_inv_pos; exact Hprod).
    assert (Hnz1 : ~ (tS1 + ts1 == 0)) by lra.
    assert (Hnz2 : ~ (tS2 + ts2 == 0)) by lra.
    pose proof (jbr_share_diff_ident tS1 ts1 tS2 ts2 Hnz1 Hnz2) as Hdiff.
    intro Hcross.
    assert (Hpos : 0 < tS2 * ts1 - tS1 * ts2) by lra.
    assert (Hm : 0 * / ((tS1 + ts1) * (tS2 + ts2))
                 < (tS2 * ts1 - tS1 * ts2) * / ((tS1 + ts1) * (tS2 + ts2)))
      by (apply Qmult_lt_compat_r; [exact Hinv | exact Hpos]).
    rewrite Qmult_0_l in Hm.
    assert (Hdivpos : 0 < (tS2 * ts1 - tS1 * ts2) / ((tS1 + ts1) * (tS2 + ts2)))
      by (unfold Qdiv; exact Hm).
    lra.
  - assert (Hsum1 : 0 < tS1 + ts1) by lra.
    assert (Hsum2 : 0 < tS2 + ts2) by lra.
    assert (Hnz1 : ~ (tS1 + ts1 == 0)) by lra.
    assert (Hnz2 : ~ (tS2 + ts2 == 0)) by lra.
    assert (Hc1 : jbr_share_S tS1 ts1 + jbr_share_s tS1 ts1 == 1)
      by (unfold jbr_share_S, jbr_share_s; field; exact Hnz1).
    assert (Hc2 : jbr_share_S tS2 ts2 + jbr_share_s tS2 ts2 == 1)
      by (unfold jbr_share_S, jbr_share_s; field; exact Hnz2).
    assert (Hprod : 0 < (tS1 + ts1) * (tS2 + ts2)) by (apply Qmult_lt_0_compat; assumption).
    assert (Hinv : 0 < / ((tS1 + ts1) * (tS2 + ts2))) by (apply jbr_pos_inv_pos; exact Hprod).
    pose proof (jbr_share_diff_ident tS1 ts1 tS2 ts2 Hnz1 Hnz2) as Hdiff.
    assert (Hpos : 0 < tS2 * ts1 - tS1 * ts2) by lra.
    assert (Hm : 0 * / ((tS1 + ts1) * (tS2 + ts2))
                 < (tS2 * ts1 - tS1 * ts2) * / ((tS1 + ts1) * (tS2 + ts2)))
      by (apply Qmult_lt_compat_r; [exact Hinv | exact Hpos]).
    rewrite Qmult_0_l in Hm.
    assert (Hdivpos : 0 < (tS2 * ts1 - tS1 * ts2) / ((tS1 + ts1) * (tS2 + ts2)))
      by (unfold Qdiv; exact Hm).
    assert (HltS : jbr_share_S tS1 ts1 < jbr_share_S tS2 ts2) by lra.
    lra.
  - assert (Hsum1 : 0 < tS1 + ts1) by lra.
    assert (Hsum2 : 0 < tS2 + ts2) by lra.
    assert (Hnz1 : ~ (tS1 + ts1 == 0)) by lra.
    assert (Hnz2 : ~ (tS2 + ts2 == 0)) by lra.
    assert (Hc1 : jbr_share_S tS1 ts1 + jbr_share_s tS1 ts1 == 1)
      by (unfold jbr_share_S, jbr_share_s; field; exact Hnz1).
    assert (Hc2 : jbr_share_S tS2 ts2 + jbr_share_s tS2 ts2 == 1)
      by (unfold jbr_share_S, jbr_share_s; field; exact Hnz2).
    lra.
Qed.

(* [unconditional]  Scale-free Q-homogeneity of channel balances and push shares,
   plus fraction-difference sign equivalence consuming the decomposition identity. *)
Theorem jbr_scale_homogeneity_and_sign_equiv :
  (forall k P Qv dS ds dL : Q,
      jbr_N_full (k * P) (k * Qv) (k * dS) (k * ds) (k * dL) ==
      (k * k) * jbr_N_full P Qv dS ds dL /\
      jbr_N_skel (k * P) (k * Qv) (k * dL) ==
      (k * k) * jbr_N_skel P Qv dL /\
      jbr_N_S (k * P) (k * Qv) (k * dS) (k * dL) ==
      (k * k) * jbr_N_S P Qv dS dL /\
      jbr_N_s (k * P) (k * Qv) (k * ds) (k * dL) ==
      (k * k) * jbr_N_s P Qv ds dL) /\
  (forall k tS ts : Q,
      ~ (k == 0) -> ~ (tS + ts == 0) ->
      jbr_share_S (k * tS) (k * ts) == jbr_share_S tS ts /\
      jbr_share_s (k * tS) (k * ts) == jbr_share_s tS ts) /\
  (forall P Qv dS ds dL : Q,
      0 < Qv -> 0 < Qv + ds - dL ->
      (((P + dS + dL) / (Qv + ds - dL) < P / Qv <-> jbr_N_full P Qv dS ds dL < 0) /\
       ((P + dS + dL) / (Qv + ds - dL) == P / Qv <-> jbr_N_full P Qv dS ds dL == 0))).
Proof.
  repeat split.
  - unfold jbr_N_full. ring.
  - unfold jbr_N_skel. ring.
  - unfold jbr_N_S. ring.
  - unfold jbr_N_s. ring.
  - unfold jbr_share_S.
    assert (Hkts : ~ (k * tS + k * ts == 0)).
    { intro Hc.
      assert (Heq : k * tS + k * ts == k * (tS + ts)) by ring.
      assert (Hpz : k * (tS + ts) == 0) by lra.
      destruct (Qmult_integral k (tS + ts) Hpz); contradiction. }
    field. split; assumption.
  - unfold jbr_share_s.
    assert (Hkts : ~ (k * tS + k * ts == 0)).
    { intro Hc.
      assert (Heq : k * tS + k * ts == k * (tS + ts)) by ring.
      assert (Hpz : k * (tS + ts) == 0) by lra.
      destruct (Qmult_integral k (tS + ts) Hpz); contradiction. }
    field. split; assumption.
  - destruct (jbr_channel_decomp_and_unification P Qv dS ds dL) as [Hunif _].
    assert (Hinv1 : 0 < / Qv) by (apply jbr_pos_inv_pos; assumption).
    assert (Hinv2 : 0 < / (Qv + ds - dL)) by (apply jbr_pos_inv_pos; assumption).
    assert (Hinvp : 0 < / Qv * / (Qv + ds - dL)) by (apply Qmult_lt_0_compat; assumption).
    assert (Hnz1 : ~ (Qv == 0)) by lra.
    assert (Hnz2 : ~ (Qv + ds - dL == 0)) by lra.
    assert (Hnzprod : ~ ((Qv + ds - dL) * Qv == 0))
      by (intro Hc; destruct (Qmult_integral _ _ Hc); contradiction).
    assert (Halg : (P + dS + dL) / (Qv + ds - dL) - P / Qv ==
                   jbr_N_full P Qv dS ds dL * (/ Qv * / (Qv + ds - dL))).
    { rewrite <- Hunif. unfold jbr_diff_num, jbr_N_full.
      assert (Hinv_eq : / (Qv + ds - dL) * / Qv == / ((Qv + ds - dL) * Qv)).
      { assert (Ha : / (Qv + ds - dL) * (Qv + ds - dL) == 1)
          by (rewrite Qmult_comm; apply Qmult_inv_r; exact Hnz2).
        assert (Hb : / Qv * Qv == 1) by (rewrite Qmult_comm; apply Qmult_inv_r; exact Hnz1).
        assert (H1 : / (Qv + ds - dL) * / Qv * ((Qv + ds - dL) * Qv) == 1).
        { transitivity ((/ (Qv + ds - dL) * (Qv + ds - dL)) * (/ Qv * Qv)).
          - ring.
          - transitivity (1 * 1).
            + apply Qmult_comp; [exact Ha | exact Hb].
            + ring. }
        assert (Hd : ((Qv + ds - dL) * Qv) * / ((Qv + ds - dL) * Qv) == 1)
          by exact (Qmult_inv_r ((Qv + ds - dL) * Qv) Hnzprod).
        assert (H2 : (/ (Qv + ds - dL) * / Qv) * (((Qv + ds - dL) * Qv) * / ((Qv + ds - dL) * Qv))
                     == / (Qv + ds - dL) * / Qv).
        { transitivity ((/ (Qv + ds - dL) * / Qv) * 1).
          - apply Qmult_comp; [reflexivity | exact Hd].
          - ring. }
        assert (H1' : 1 == (/ (Qv + ds - dL) * / Qv) * ((Qv + ds - dL) * Qv))
          by exact (jbr_qeq_sym _ _ H1).
        assert (H4 : / ((Qv + ds - dL) * Qv) == 1 * / ((Qv + ds - dL) * Qv)) by ring.
        assert (H1'' : 1 * / ((Qv + ds - dL) * Qv) ==
                       ((/ (Qv + ds - dL) * / Qv) * ((Qv + ds - dL) * Qv)) * / ((Qv + ds - dL) * Qv))
          by (apply Qmult_comp; [exact H1' | reflexivity]).
        assert (H2' : ((/ (Qv + ds - dL) * / Qv) * ((Qv + ds - dL) * Qv)) * / ((Qv + ds - dL) * Qv)
                      == / (Qv + ds - dL) * / Qv).
        { transitivity ((/ (Qv + ds - dL) * / Qv) * (((Qv + ds - dL) * Qv) * / ((Qv + ds - dL) * Qv))).
          - ring.
          - exact H2. }
        exact (jbr_qeq_sym _ _ (Qeq_trans _ _ _ H4 (Qeq_trans _ _ _ H1'' H2'))). }
      transitivity (((P + dS + dL) * Qv - P * (Qv + ds - dL)) / ((Qv + ds - dL) * Qv)).
      - field. split; assumption.
      - unfold Qdiv. rewrite <- Hinv_eq.
        assert (Hc : / (Qv + ds - dL) * / Qv == / Qv * / (Qv + ds - dL)) by ring.
        rewrite <- Hc. ring. }
    intro Hlt.
    unfold Qdiv in Hlt.
    assert (Hm1 : (P + dS + dL) * / (Qv + ds - dL) * Qv < P * / Qv * Qv)
      by (apply Qmult_lt_compat_r; [exact H | exact Hlt]).
    rewrite !jbr_mul_div_cancel in Hm1 by exact Hnz1.
    assert (Hm2 : (P + dS + dL) * / (Qv + ds - dL) * Qv * (Qv + ds - dL) < P * (Qv + ds - dL))
      by (apply Qmult_lt_compat_r; [exact H0 | exact Hm1]).
    assert (Hre : (P + dS + dL) * / (Qv + ds - dL) * Qv * (Qv + ds - dL) == (P + dS + dL) * Qv).
    { transitivity ((P + dS + dL) * Qv * (/ (Qv + ds - dL) * (Qv + ds - dL))).
      - ring.
      - assert (Hinv2c : / (Qv + ds - dL) * (Qv + ds - dL) == 1)
          by (rewrite Qmult_comm; apply Qmult_inv_r; exact Hnz2).
        transitivity ((P + dS + dL) * Qv * 1).
        + apply Qmult_comp; [reflexivity | exact Hinv2c].
        + ring. }
    unfold jbr_diff_num in Hunif. lra.
  - destruct (jbr_channel_decomp_and_unification P Qv dS ds dL) as [Hunif _].
    assert (Hinv1 : 0 < / Qv) by (apply jbr_pos_inv_pos; assumption).
    assert (Hinv2 : 0 < / (Qv + ds - dL)) by (apply jbr_pos_inv_pos; assumption).
    assert (Hinvp : 0 < / Qv * / (Qv + ds - dL)) by (apply Qmult_lt_0_compat; assumption).
    assert (Hnz1 : ~ (Qv == 0)) by lra.
    assert (Hnz2 : ~ (Qv + ds - dL == 0)) by lra.
    assert (Hnzprod : ~ ((Qv + ds - dL) * Qv == 0))
      by (intro Hc; destruct (Qmult_integral _ _ Hc); contradiction).
    assert (Halg : (P + dS + dL) / (Qv + ds - dL) - P / Qv ==
                   jbr_N_full P Qv dS ds dL * (/ Qv * / (Qv + ds - dL))).
    { rewrite <- Hunif. unfold jbr_diff_num, jbr_N_full.
      assert (Hinv_eq : / (Qv + ds - dL) * / Qv == / ((Qv + ds - dL) * Qv)).
      { assert (Ha : / (Qv + ds - dL) * (Qv + ds - dL) == 1)
          by (rewrite Qmult_comm; apply Qmult_inv_r; exact Hnz2).
        assert (Hb : / Qv * Qv == 1) by (rewrite Qmult_comm; apply Qmult_inv_r; exact Hnz1).
        assert (H1 : / (Qv + ds - dL) * / Qv * ((Qv + ds - dL) * Qv) == 1).
        { transitivity ((/ (Qv + ds - dL) * (Qv + ds - dL)) * (/ Qv * Qv)).
          - ring.
          - transitivity (1 * 1).
            + apply Qmult_comp; [exact Ha | exact Hb].
            + ring. }
        assert (Hd : ((Qv + ds - dL) * Qv) * / ((Qv + ds - dL) * Qv) == 1)
          by exact (Qmult_inv_r ((Qv + ds - dL) * Qv) Hnzprod).
        assert (H2 : (/ (Qv + ds - dL) * / Qv) * (((Qv + ds - dL) * Qv) * / ((Qv + ds - dL) * Qv))
                     == / (Qv + ds - dL) * / Qv).
        { transitivity ((/ (Qv + ds - dL) * / Qv) * 1).
          - apply Qmult_comp; [reflexivity | exact Hd].
          - ring. }
        assert (H1' : 1 == (/ (Qv + ds - dL) * / Qv) * ((Qv + ds - dL) * Qv))
          by exact (jbr_qeq_sym _ _ H1).
        assert (H4 : / ((Qv + ds - dL) * Qv) == 1 * / ((Qv + ds - dL) * Qv)) by ring.
        assert (H1'' : 1 * / ((Qv + ds - dL) * Qv) ==
                       ((/ (Qv + ds - dL) * / Qv) * ((Qv + ds - dL) * Qv)) * / ((Qv + ds - dL) * Qv))
          by (apply Qmult_comp; [exact H1' | reflexivity]).
        assert (H2' : ((/ (Qv + ds - dL) * / Qv) * ((Qv + ds - dL) * Qv)) * / ((Qv + ds - dL) * Qv)
                      == / (Qv + ds - dL) * / Qv).
        { transitivity ((/ (Qv + ds - dL) * / Qv) * (((Qv + ds - dL) * Qv) * / ((Qv + ds - dL) * Qv))).
          - ring.
          - exact H2. }
        exact (jbr_qeq_sym _ _ (Qeq_trans _ _ _ H4 (Qeq_trans _ _ _ H1'' H2'))). }
      transitivity (((P + dS + dL) * Qv - P * (Qv + ds - dL)) / ((Qv + ds - dL) * Qv)).
      - field. split; assumption.
      - unfold Qdiv. rewrite <- Hinv_eq.
        assert (Hc : / (Qv + ds - dL) * / Qv == / Qv * / (Qv + ds - dL)) by ring.
        rewrite <- Hc. ring. }
    intro Hneg.
    assert (Hm : jbr_N_full P Qv dS ds dL * (/ Qv * / (Qv + ds - dL)) < 0 * (/ Qv * / (Qv + ds - dL)))
      by (apply Qmult_lt_compat_r; [exact Hinvp | exact Hneg]).
    rewrite Qmult_0_l in Hm.
    assert (Hsub : (P + dS + dL) / (Qv + ds - dL) - P / Qv < 0) by lra.
    lra.
  - destruct (jbr_channel_decomp_and_unification P Qv dS ds dL) as [Hunif _].
    assert (Hnz1 : ~ (Qv == 0)) by lra.
    assert (Hnz2 : ~ (Qv + ds - dL == 0)) by lra.
    intro Heq.
    unfold Qdiv in Heq.
    assert (Hm1 : (P + dS + dL) * / (Qv + ds - dL) * Qv == P * / Qv * Qv)
      by (apply Qmult_comp; [exact Heq | reflexivity]).
    rewrite !jbr_mul_div_cancel in Hm1 by exact Hnz1.
    assert (Hm2 : (P + dS + dL) * / (Qv + ds - dL) * Qv * (Qv + ds - dL) == P * (Qv + ds - dL))
      by (apply Qmult_comp; [exact Hm1 | reflexivity]).
    assert (Hinv2c : / (Qv + ds - dL) * (Qv + ds - dL) == 1)
      by (rewrite Qmult_comm; apply Qmult_inv_r; exact Hnz2).
    assert (Hre : (P + dS + dL) * / (Qv + ds - dL) * Qv * (Qv + ds - dL) == (P + dS + dL) * Qv).
    { transitivity ((P + dS + dL) * Qv * (/ (Qv + ds - dL) * (Qv + ds - dL))).
      - ring.
      - transitivity ((P + dS + dL) * Qv * 1).
        + apply Qmult_comp; [reflexivity | exact Hinv2c].
        + ring. }
    unfold jbr_diff_num in Hunif. lra.
  - destruct (jbr_channel_decomp_and_unification P Qv dS ds dL) as [Hunif _].
    assert (Hinv1 : 0 < / Qv) by (apply jbr_pos_inv_pos; assumption).
    assert (Hinv2 : 0 < / (Qv + ds - dL)) by (apply jbr_pos_inv_pos; assumption).
    assert (Hinvp : 0 < / Qv * / (Qv + ds - dL)) by (apply Qmult_lt_0_compat; assumption).
    assert (Hnz1 : ~ (Qv == 0)) by lra.
    assert (Hnz2 : ~ (Qv + ds - dL == 0)) by lra.
    assert (Hnzprod : ~ ((Qv + ds - dL) * Qv == 0))
      by (intro Hc; destruct (Qmult_integral _ _ Hc); contradiction).
    assert (Halg : (P + dS + dL) / (Qv + ds - dL) - P / Qv ==
                   jbr_N_full P Qv dS ds dL * (/ Qv * / (Qv + ds - dL))).
    { rewrite <- Hunif. unfold jbr_diff_num, jbr_N_full.
      assert (Hinv_eq : / (Qv + ds - dL) * / Qv == / ((Qv + ds - dL) * Qv)).
      { assert (Ha : / (Qv + ds - dL) * (Qv + ds - dL) == 1)
          by (rewrite Qmult_comm; apply Qmult_inv_r; exact Hnz2).
        assert (Hb : / Qv * Qv == 1) by (rewrite Qmult_comm; apply Qmult_inv_r; exact Hnz1).
        assert (H1 : / (Qv + ds - dL) * / Qv * ((Qv + ds - dL) * Qv) == 1).
        { transitivity ((/ (Qv + ds - dL) * (Qv + ds - dL)) * (/ Qv * Qv)).
          - ring.
          - transitivity (1 * 1).
            + apply Qmult_comp; [exact Ha | exact Hb].
            + ring. }
        assert (Hd : ((Qv + ds - dL) * Qv) * / ((Qv + ds - dL) * Qv) == 1)
          by exact (Qmult_inv_r ((Qv + ds - dL) * Qv) Hnzprod).
        assert (H2 : (/ (Qv + ds - dL) * / Qv) * (((Qv + ds - dL) * Qv) * / ((Qv + ds - dL) * Qv))
                     == / (Qv + ds - dL) * / Qv).
        { transitivity ((/ (Qv + ds - dL) * / Qv) * 1).
          - apply Qmult_comp; [reflexivity | exact Hd].
          - ring. }
        assert (H1' : 1 == (/ (Qv + ds - dL) * / Qv) * ((Qv + ds - dL) * Qv))
          by exact (jbr_qeq_sym _ _ H1).
        assert (H4 : / ((Qv + ds - dL) * Qv) == 1 * / ((Qv + ds - dL) * Qv)) by ring.
        assert (H1'' : 1 * / ((Qv + ds - dL) * Qv) ==
                       ((/ (Qv + ds - dL) * / Qv) * ((Qv + ds - dL) * Qv)) * / ((Qv + ds - dL) * Qv))
          by (apply Qmult_comp; [exact H1' | reflexivity]).
        assert (H2' : ((/ (Qv + ds - dL) * / Qv) * ((Qv + ds - dL) * Qv)) * / ((Qv + ds - dL) * Qv)
                      == / (Qv + ds - dL) * / Qv).
        { transitivity ((/ (Qv + ds - dL) * / Qv) * (((Qv + ds - dL) * Qv) * / ((Qv + ds - dL) * Qv))).
          - ring.
          - exact H2. }
        exact (jbr_qeq_sym _ _ (Qeq_trans _ _ _ H4 (Qeq_trans _ _ _ H1'' H2'))). }
      transitivity (((P + dS + dL) * Qv - P * (Qv + ds - dL)) / ((Qv + ds - dL) * Qv)).
      - field. split; assumption.
      - unfold Qdiv. rewrite <- Hinv_eq.
        assert (Hc : / (Qv + ds - dL) * / Qv == / Qv * / (Qv + ds - dL)) by ring.
        rewrite <- Hc. ring. }
    intro Hz.
    assert (Hz1 : jbr_N_full P Qv dS ds dL * (/ Qv * / (Qv + ds - dL)) == 0).
    { transitivity (0 * (/ Qv * / (Qv + ds - dL))).
      - apply Qmult_comp; [exact Hz | reflexivity].
      - ring. }
    assert (Hz2 : (P + dS + dL) / (Qv + ds - dL) - P / Qv == 0)
      by exact (Qeq_trans _ _ _ Halg Hz1).
    assert (Hadd : ((P + dS + dL) / (Qv + ds - dL) - P / Qv) + P / Qv == 0 + P / Qv)
      by (apply Qplus_comp; [exact Hz2 | reflexivity]).
    assert (Hlhs : (P + dS + dL) / (Qv + ds - dL) ==
                   ((P + dS + dL) / (Qv + ds - dL) - P / Qv) + P / Qv)
      by (unfold Qdiv; ring).
    assert (Hrhs : 0 + P / Qv == P / Qv) by ring.
    exact (Qeq_trans _ _ _ Hlhs (Qeq_trans _ _ _ Hadd Hrhs)).
Qed.

(* ============================================================ *)
(*  Section 2.  Pure Z/Q grid refinement & bisection theorems.   *)
(* ============================================================ *)

Definition jbr_zrat (num den : Z) : Q := Qmake num (Z.to_pos den).

(* [unconditional]  Unit-step width bound on any positive rational grid a1 > 0. *)
Theorem jbr_grid_unit_width_bound :
  forall a1 b_lo b_hi : Z,
    (0 < a1)%Z ->
    (b_lo <= b_hi)%Z ->
    (b_hi - b_lo <= 1)%Z ->
    jbr_zrat b_hi a1 - jbr_zrat b_lo a1 <= 1 / (a1 # 1).
Proof.
  intros a1 b_lo b_hi Ha Hle Hstep.
  assert (Hdiff : jbr_zrat b_hi a1 - jbr_zrat b_lo a1 == zzQ_of_Z (b_hi - b_lo)%Z / (a1 # 1)).
  { unfold jbr_zrat, zzQ_of_Z, Qdiv, Qminus, Qplus, Qopp, Qeq.
    destruct a1 as [| p | p]; [lia | | lia].
    unfold Qinv, Qnum, Qden; simpl. nia. }
  assert (HstepQ : zzQ_of_Z (b_hi - b_lo)%Z <= 1).
  { unfold zzQ_of_Z. change ((b_hi - b_lo) * 1 <= 1 * 1)%Z. lia. }
  assert (HaQ : 0 < a1 # 1).
  { change (0 * 1 < a1 * 1)%Z. lia. }
  assert (Hz1 : 0 <= / (a1 # 1)) by (apply jbr_pos_inv_nonneg; exact HaQ).
  assert (Hmul : zzQ_of_Z (b_hi - b_lo)%Z / (a1 # 1) <= 1 / (a1 # 1)).
  { unfold Qdiv.
    exact (Qmult_le_compat_r _ _ (/ (a1 # 1)) HstepQ Hz1). }
  assert (Hle_eq : jbr_zrat b_hi a1 - jbr_zrat b_lo a1 <= zzQ_of_Z (b_hi - b_lo)%Z / (a1 # 1))
    by (apply (proj2 (Qle_lteq _ _)); right; exact Hdiff).
  exact (Qle_trans _ _ _ Hle_eq Hmul).
Qed.

(* [unconditional]  10^-4 grid resolution theorem: any denominator a1 >= 10000
   with unit integer step achieves rational bracket width <= 1/10000. *)
Theorem jbr_grid_1e4_resolution :
  forall a1 b_lo b_hi : Z,
    (10000 <= a1)%Z ->
    (b_lo <= b_hi)%Z ->
    (b_hi - b_lo <= 1)%Z ->
    jbr_zrat b_hi a1 - jbr_zrat b_lo a1 <= 1 / 10000.
Proof.
  intros a1 b_lo b_hi Ha10k Hle Hstep.
  assert (HaZ : (0 < a1)%Z) by lia.
  set (qa1 := a1 # 1).
  assert (Ha : 0 < qa1) by (unfold qa1; change (0 * 1 < a1 * 1)%Z; lia).
  pose proof (jbr_grid_unit_width_bound a1 b_lo b_hi HaZ Hle Hstep) as Hw.
  assert (H10k : 0 < 10000) by (change (0 * 1 < 10000 * 1)%Z; lia).
  assert (Hinv_le : / qa1 <= / 10000).
  { assert (Hi10 : 0 < / 10000) by (apply jbr_pos_inv_pos; exact H10k).
    assert (Hu : qa1 * / qa1 == 1) by (apply Qmult_inv_r; lra).
    assert (Hnz10 : ~ (10000 == 0)) by lra.
    destruct (Qlt_le_dec (/ qa1) (/ 10000)) as [Hdone | Hgt].
    - lra.
    - destruct (proj1 (Qle_lteq _ _) Hgt) as [Hgt_lt | Hgt_eq].
      + exfalso.
        assert (Hza : 0 <= qa1) by lra.
        assert (Hmul : / 10000 * qa1 < / qa1 * qa1)
          by (apply Qmult_lt_compat_r; [exact Ha | exact Hgt_lt]).
        assert (Hcomm : / qa1 * qa1 == 1) by (rewrite Qmult_comm; exact Hu).
        assert (Hlt1 : / 10000 * qa1 < 1)
          by exact (jbr_lt_eq_trans (/ 10000 * qa1) (/ qa1 * qa1) 1 Hmul Hcomm).
        assert (Hmul2 : / 10000 * qa1 * 10000 < 1 * 10000)
          by (apply Qmult_lt_compat_r; [exact H10k | exact Hlt1]).
        assert (Hcomm10 : qa1 * / 10000 * 10000 == / 10000 * qa1 * 10000) by ring.
        assert (Hmul2' : qa1 * / 10000 * 10000 < 1 * 10000)
          by exact (jbr_eq_lt_trans (qa1 * / 10000 * 10000) (/ 10000 * qa1 * 10000) (1 * 10000) Hcomm10 Hmul2).
        assert (Hcancel : qa1 == qa1 * / 10000 * 10000)
          by (apply jbr_qeq_sym; apply jbr_mul_div_cancel; exact Hnz10).
        assert (Ha_lt : qa1 < 1 * 10000)
          by exact (jbr_eq_lt_trans qa1 (qa1 * / 10000 * 10000) (1 * 10000) Hcancel Hmul2').
        assert (Ha_ltZ : (a1 < 10000)%Z).
        { unfold qa1 in Ha_lt. change (a1 * 1 < 10000 * 1)%Z in Ha_lt. lia. }
        lia.
      + assert (Hmul : / 10000 * qa1 == / qa1 * qa1)
          by (apply Qmult_comp; [exact Hgt_eq | reflexivity]).
        assert (Hcomm : / qa1 * qa1 == 1) by (rewrite Qmult_comm; exact Hu).
        assert (Heq1 : / 10000 * qa1 == 1) by exact (Qeq_trans _ _ _ Hmul Hcomm).
        assert (Hmul2 : / 10000 * qa1 * 10000 == 1 * 10000)
          by (apply Qmult_comp; [exact Heq1 | reflexivity]).
        assert (Hcomm10 : qa1 * / 10000 * 10000 == / 10000 * qa1 * 10000) by ring.
        assert (Hcancel : qa1 == qa1 * / 10000 * 10000)
          by (apply jbr_qeq_sym; apply jbr_mul_div_cancel; exact Hnz10).
        assert (Ha_eq : qa1 == 1 * 10000)
          by exact (Qeq_trans _ _ _ Hcancel (Qeq_trans _ _ _ Hcomm10 Hmul2)).
        assert (Hqa_eq : qa1 == 10000).
        { transitivity (1 * 10000); [exact Ha_eq | ring]. }
        unfold qa1 in Hqa_eq. change (a1 * 1 = 10000 * 1)%Z in Hqa_eq.
        assert (Ha10000 : (a1 = 10000)%Z) by lia.
        unfold qa1. rewrite Ha10000. apply (proj2 (Qle_lteq _ _)). right. reflexivity. }
  assert (Hdiv_le : 1 / qa1 <= 1 / 10000).
  { unfold Qdiv.
    assert (Hd1 : 1 / qa1 <= / qa1) by (apply (proj2 (Qle_lteq _ _)); right; exact (Qmult_1_l _)).
    assert (Hd2 : / 10000 <= 1 / 10000) by (apply (proj2 (Qle_lteq _ _)); right; apply jbr_qeq_sym; exact (Qmult_1_l _)).
    exact (Qle_trans _ _ _ Hd1 (Qle_trans _ _ _ Hinv_le Hd2)). }
  exact (Qle_trans _ _ _ Hw Hdiv_le).
Qed.

(* [unconditional]  Integer bisection midpoint strictly narrows both sub-brackets. *)
Theorem jbr_bisect_strict_narrowing :
  forall a1 b_lo b_hi : Z,
    (0 < a1)%Z ->
    (b_lo + 1 < b_hi)%Z ->
    let mid := ((b_lo + b_hi) / 2)%Z in
    (b_lo < mid /\ mid < b_hi)%Z /\
    jbr_zrat mid a1 - jbr_zrat b_lo a1 < jbr_zrat b_hi a1 - jbr_zrat b_lo a1 /\
    jbr_zrat b_hi a1 - jbr_zrat mid a1 < jbr_zrat b_hi a1 - jbr_zrat b_lo a1.
Proof.
  intros a1 b_lo b_hi Ha Hgap.
  cbv zeta.
  assert (Hmid : (b_lo < (b_lo + b_hi) / 2 /\ (b_lo + b_hi) / 2 < b_hi)%Z).
  { pose proof (Z.div_mod (b_lo + b_hi) 2 ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound (b_lo + b_hi) 2 ltac:(lia)) as Hmb.
    lia. }
  destruct Hmid as [Hml Hmr].
  set (qa1 := a1 # 1).
  assert (HaQ : 0 < qa1) by (unfold qa1; change (0 * 1 < a1 * 1)%Z; lia).
  assert (Hinv : 0 < / qa1) by (apply jbr_pos_inv_pos; exact HaQ).
  assert (Hleft_eq : jbr_zrat b_hi a1 - jbr_zrat b_lo a1 - (jbr_zrat ((b_lo + b_hi) / 2) a1 - jbr_zrat b_lo a1)
                     == zzQ_of_Z (b_hi - (b_lo + b_hi) / 2)%Z / qa1).
  { unfold jbr_zrat, zzQ_of_Z, qa1, Qdiv, Qminus, Qplus, Qopp, Qeq.
    destruct a1 as [| p | p]; [lia | | lia].
    unfold Qinv, Qnum, Qden; simpl. nia. }
  assert (Hright_eq : jbr_zrat b_hi a1 - jbr_zrat b_lo a1 - (jbr_zrat b_hi a1 - jbr_zrat ((b_lo + b_hi) / 2) a1)
                      == zzQ_of_Z ((b_lo + b_hi) / 2 - b_lo)%Z / qa1).
  { unfold jbr_zrat, zzQ_of_Z, qa1, Qdiv, Qminus, Qplus, Qopp, Qeq.
    destruct a1 as [| p | p]; [lia | | lia].
    unfold Qinv, Qnum, Qden; simpl. nia. }
  split.
  - split; [exact Hml | exact Hmr].
  - split.
    + assert (Hpos : 0 < zzQ_of_Z (b_hi - (b_lo + b_hi) / 2)%Z).
      { unfold zzQ_of_Z. change (0 * 1 < (b_hi - (b_lo + b_hi) / 2) * 1)%Z. lia. }
      assert (Hm : 0 * / qa1 < zzQ_of_Z (b_hi - (b_lo + b_hi) / 2)%Z * / qa1)
        by (apply Qmult_lt_compat_r; [exact Hinv | exact Hpos]).
      rewrite Qmult_0_l in Hm. unfold Qdiv in Hleft_eq. lra.
    + assert (Hpos : 0 < zzQ_of_Z ((b_lo + b_hi) / 2 - b_lo)%Z).
      { unfold zzQ_of_Z. change (0 * 1 < ((b_lo + b_hi) / 2 - b_lo) * 1)%Z. lia. }
      assert (Hm : 0 * / qa1 < zzQ_of_Z ((b_lo + b_hi) / 2 - b_lo)%Z * / qa1)
        by (apply Qmult_lt_compat_r; [exact Hinv | exact Hpos]).
      rewrite Qmult_0_l in Hm. unfold Qdiv in Hright_eq. lra.
Qed.

(* [unconditional]  Dyadic doubling preserves both rational endpoints identically
   while strictly halving the grid resolution unit (exact step used in R1->R2, R3->R4, R4->R5). *)
Theorem jbr_dyadic_doubling_nesting :
  forall a1 b_lo b_hi : Z,
    (0 < a1)%Z ->
    (b_lo < b_hi)%Z ->
    jbr_zrat b_lo a1 == jbr_zrat (2 * b_lo)%Z (2 * a1)%Z /\
    jbr_zrat b_hi a1 == jbr_zrat (2 * b_hi)%Z (2 * a1)%Z /\
    1 / jbr_zrat (2 * a1)%Z 1 < 1 / jbr_zrat a1 1.
Proof.
  intros a1 b_lo b_hi Ha Hlt.
  set (qa1 := a1 # 1).
  set (q2a := (2 * a1)%Z # 1).
  assert (HaQ : 0 < qa1) by (unfold qa1; change (0 * 1 < a1 * 1)%Z; lia).
  assert (Hinv_lt : / q2a < / qa1).
  { assert (H2a : 0 < q2a) by (unfold q2a; change (0 * 1 < (2 * a1) * 1)%Z; lia).
    assert (Hi2 : 0 < / q2a) by (apply jbr_pos_inv_pos; exact H2a).
    assert (Hia : 0 < / qa1) by (apply jbr_pos_inv_pos; exact HaQ).
    assert (HltQ : qa1 < q2a) by (unfold qa1, q2a; change (a1 * 1 < (2 * a1) * 1)%Z; lia).
    assert (Hz1 : 0 <= qa1) by lra.
    assert (Hmul : qa1 * / qa1 < q2a * / qa1) by (apply Qmult_lt_compat_r; [exact Hia | exact HltQ]).
    assert (Hua : qa1 * / qa1 == 1) by (apply Qmult_inv_r; lra).
    assert (Hua' : 1 == qa1 * / qa1) by (apply jbr_qeq_sym; exact Hua).
    assert (Hlt1 : 1 < q2a * / qa1)
      by exact (jbr_eq_lt_trans 1 (qa1 * / qa1) (q2a * / qa1) Hua' Hmul).
    assert (Hmul2 : / q2a * qa1 < / q2a * q2a).
    { assert (Hc1 : / q2a * qa1 == qa1 * / q2a) by ring.
      assert (Hc2 : q2a * / q2a == / q2a * q2a) by ring.
      assert (Hm2a : qa1 * / q2a < q2a * / q2a)
        by (apply Qmult_lt_compat_r; [exact Hi2 | exact HltQ]).
      exact (jbr_eq_lt_trans (/ q2a * qa1) (qa1 * / q2a) (/ q2a * q2a)
               Hc1 (jbr_lt_eq_trans (qa1 * / q2a) (q2a * / q2a) (/ q2a * q2a) Hm2a Hc2)). }
    assert (Hu2 : / q2a * q2a == 1) by (rewrite Qmult_comm; apply Qmult_inv_r; lra).
    assert (Hinv_lt1 : / q2a * qa1 < 1)
      by exact (jbr_lt_eq_trans (/ q2a * qa1) (/ q2a * q2a) 1 Hmul2 Hu2).
    assert (Hca : / qa1 * qa1 == 1) by (rewrite Qmult_comm; exact Hua).
    assert (Hca' : 1 == / qa1 * qa1) by exact (jbr_qeq_sym _ _ Hca).
    assert (Hinv_lt2 : / q2a * qa1 < / qa1 * qa1)
      by exact (jbr_lt_eq_trans (/ q2a * qa1) 1 (/ qa1 * qa1) Hinv_lt1 Hca').
    assert (Hmul4 : / q2a * qa1 * / qa1 < / qa1 * qa1 * / qa1)
      by (apply Qmult_lt_compat_r; [exact Hia | exact Hinv_lt2]).
    assert (Hd1 : / q2a * qa1 * / qa1 == / q2a).
    { transitivity (/ q2a * (qa1 * / qa1)); [ring |].
      transitivity (/ q2a * 1); [apply Qmult_comp; [reflexivity | exact Hua] | ring]. }
    assert (Hd2 : / qa1 * qa1 * / qa1 == / qa1).
    { transitivity (/ qa1 * (qa1 * / qa1)); [ring |].
      transitivity (/ qa1 * 1); [apply Qmult_comp; [reflexivity | exact Hua] | ring]. }
    assert (Hd1' : / q2a == / q2a * qa1 * / qa1) by (apply jbr_qeq_sym; exact Hd1).
    assert (Hd2' : / qa1 * qa1 * / qa1 == / qa1) by exact Hd2.
    exact (jbr_eq_lt_trans (/ q2a) (/ q2a * qa1 * / qa1) (/ qa1)
             Hd1' (jbr_lt_eq_trans (/ q2a * qa1 * / qa1) (/ qa1 * qa1 * / qa1) (/ qa1) Hmul4 Hd2')). }
  repeat split.
  - unfold jbr_zrat, Qeq, Qnum, Qden. repeat rewrite Z2Pos.id by lia. ring.
  - unfold jbr_zrat, Qeq, Qnum, Qden. repeat rewrite Z2Pos.id by lia. ring.
  - unfold jbr_zrat, q2a, qa1, Qdiv. repeat rewrite Z2Pos.id by lia.
    assert (Hl1 : 1 * / ((2 * a1)%Z # 1) == / q2a) by exact (Qmult_1_l (/ q2a)).
    assert (Hl2 : / qa1 == 1 * / qa1) by (apply jbr_qeq_sym; exact (Qmult_1_l (/ qa1))).
    exact (jbr_eq_lt_trans (1 * / ((2 * a1)%Z # 1)) (/ q2a) (1 * / qa1)
             Hl1 (jbr_lt_eq_trans (/ q2a) (/ qa1) (1 * / qa1) Hinv_lt Hl2)).
Qed.

(* ============================================================ *)
(*  Section 3.  Closed Q refinement ladder, crossing drift,      *)
(*             push-share curve & checker soundness faces.       *)
(* ============================================================ *)

(* [unconditional about recorded coordinates]  Strict 5-scale refinement nesting chain
   R0 (MU-074, width 1/2500) -> R1 (1/10000) -> R2 (1/20000) -> R3 (1/50000) ->
   R4 (1/100000) -> R5 (1/200000), strictly inside both [147/100, 3/2] and
   [146/100, 148/100], with exact width narrowing ratios 4x, 40x, 80x vs MU-074
   and 20x finer than the 10^-4 grid. *)
Theorem jbr_refinement_ladder_nesting :
  @zzId bool true (andb (zzQlt_bool jbr_band_lo jbr_r0_lo)
    (andb (zzQlt_bool jbr_r0_lo jbr_r1_lo)
    (andb (zzQlt_bool jbr_r1_lo jbr_r2_lo)
    (andb (zzQlt_bool jbr_r2_lo jbr_r3_lo)
    (andb (zzQlt_bool jbr_r3_lo jbr_r4_lo)
    (andb (Qeq_bool jbr_r4_lo jbr_r5_lo)
    (andb (zzQlt_bool jbr_r5_lo jbr_r5_hi)
    (andb (zzQlt_bool jbr_r5_hi jbr_r4_hi)
    (andb (Qeq_bool jbr_r4_hi jbr_r3_hi)
    (andb (Qeq_bool jbr_r3_hi jbr_r2_hi)
    (andb (Qeq_bool jbr_r2_hi jbr_r1_hi)
    (andb (zzQlt_bool jbr_r1_hi jbr_r0_hi)
    (andb (zzQlt_bool jbr_r0_hi jbr_cons_hi)
    (andb (zzQlt_bool jbr_cons_hi jbr_band_hi)
    (andb (Qeq_bool (jbr_r1_hi - jbr_r1_lo) (1 # 10000))
    (andb (Qeq_bool (jbr_r2_hi - jbr_r2_lo) (1 # 20000))
    (andb (Qeq_bool (jbr_r3_hi - jbr_r3_lo) (1 # 50000))
    (andb (Qeq_bool (jbr_r4_hi - jbr_r4_lo) (1 # 100000))
    (andb (Qeq_bool (jbr_r5_hi - jbr_r5_lo) (1 # 200000))
    (andb (Qeq_bool (jbr_r0_hi - jbr_r0_lo) ((4 # 1) * (jbr_r1_hi - jbr_r1_lo)))
    (andb (Qeq_bool (jbr_r0_hi - jbr_r0_lo) ((40 # 1) * (jbr_r4_hi - jbr_r4_lo)))
    (Qeq_bool (jbr_r0_hi - jbr_r0_lo) ((80 # 1) * (jbr_r5_hi - jbr_r5_lo)))))))))))))))))))))))).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional about recorded coordinates]  Strict convexity drift of the implied
   linear crossing coordinates across R1..R5 inside the R4 bracket (147269/100000, 14727/10000),
   with positive drift strictly below 1/1000000 and crossing weights lam_star in (0, 1). *)
Theorem jbr_crossing_convexity_drift :
  @zzId bool true (andb (zzQlt_bool jbr_r5_lo jbr_r5_ys_lo)
    (andb (zzQlt_bool jbr_r5_ys_lo jbr_r5_ys_hi)
    (andb (zzQlt_bool jbr_r5_ys_hi jbr_r4_ys_lo)
    (andb (zzQlt_bool jbr_r4_ys_lo jbr_r4_ys_hi)
    (andb (zzQlt_bool jbr_r4_ys_hi jbr_r3_ys_lo)
    (andb (zzQlt_bool jbr_r3_ys_lo jbr_r3_ys_hi)
    (andb (zzQlt_bool jbr_r3_ys_hi jbr_r2_ys_lo)
    (andb (zzQlt_bool jbr_r2_ys_lo jbr_r2_ys_hi)
    (andb (zzQlt_bool jbr_r2_ys_hi jbr_r1_ys_lo)
    (andb (zzQlt_bool jbr_r1_ys_lo jbr_r1_ys_hi)
    (andb (zzQlt_bool jbr_r1_ys_hi jbr_r4_hi)
    (andb (zzQlt_bool 0 (jbr_r1_ys_lo - jbr_r5_ys_hi))
    (andb (zzQlt_bool (jbr_r1_ys_lo - jbr_r5_ys_hi) (1 # 1000000))
    (andb (zzQlt_bool 0 jbr_r1_lam_lo)
    (andb (zzQlt_bool jbr_r1_lam_lo jbr_r1_lam_hi)
    (andb (zzQlt_bool jbr_r1_lam_hi 1)
    (andb (zzQlt_bool 0 jbr_r5_lam_lo)
    (andb (zzQlt_bool jbr_r5_lam_lo jbr_r5_lam_hi)
    (zzQlt_bool jbr_r5_lam_hi 1))))))))))))))))))).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional about recorded coordinates]  At both refined R5 endpoints, the 9-digit
   outward push-share enclosures are strictly separated, strictly inside (45/100, 46/100)
   for share_S and (54/100, 55/100) for share_s, and satisfy exact complementarity == 1. *)
Theorem jbr_refined_flip_push_shares :
  @zzId bool true (andb (zzQlt_bool (45 # 100) jbr_r5_lo_shS_lo)
    (andb (zzQlt_bool jbr_r5_lo_shS_lo jbr_r5_lo_shS_hi)
    (andb (zzQlt_bool jbr_r5_lo_shS_hi jbr_r5_hi_shS_lo)
    (andb (zzQlt_bool jbr_r5_hi_shS_lo jbr_r5_hi_shS_hi)
    (andb (zzQlt_bool jbr_r5_hi_shS_hi (46 # 100))
    (andb (zzQlt_bool (54 # 100) jbr_r5_hi_shs_lo)
    (andb (zzQlt_bool jbr_r5_hi_shs_lo jbr_r5_hi_shs_hi)
    (andb (zzQlt_bool jbr_r5_hi_shs_hi jbr_r5_lo_shs_lo)
    (andb (zzQlt_bool jbr_r5_lo_shs_lo jbr_r5_lo_shs_hi)
    (andb (zzQlt_bool jbr_r5_lo_shs_hi (55 # 100))
    (andb (Qeq_bool (jbr_r5_lo_shS_lo + jbr_r5_lo_shs_hi) 1)
    (andb (Qeq_bool (jbr_r5_lo_shS_hi + jbr_r5_lo_shs_lo) 1)
    (andb (Qeq_bool (jbr_r5_hi_shS_lo + jbr_r5_hi_shs_hi) 1)
    (Qeq_bool (jbr_r5_hi_shS_hi + jbr_r5_hi_shs_lo) 1)))))))))))))).
Proof. vm_compute. exact zz_id_refl. Qed.

(* Recursive pure-Q push-share curve checkers (Set-level bool). *)
Definition jbr_knot_t : Type := (Q * (Q * Q)) * (Q * Q).

Definition jbr_band_knot_ok (item : jbr_knot_t) : bool :=
  let '(yp, ps) := item in
  let '(y, pS) := yp in
  let '(sSlo, sShi) := pS in
  let '(sslo, sshi) := ps in
  andb (zzQlt_bool (44 # 100) sSlo)
  (andb (zzQlt_bool sSlo sShi)
  (andb (zzQlt_bool sShi (48 # 100))
  (andb (zzQlt_bool (52 # 100) sslo)
  (andb (zzQlt_bool sslo sshi)
  (andb (zzQlt_bool sshi (56 # 100))
  (andb (Qeq_bool (sSlo + sshi) 1)
        (Qeq_bool (sShi + sslo) 1))))))).

Definition jbr_inband_step_ok (cur nxt : jbr_knot_t) : bool :=
  let '(yp1, ps1) := cur in
  let '(y1, pS1) := yp1 in
  let '(yp2, ps2) := nxt in
  let '(y2, pS2) := yp2 in
  let '(sSlo1, sShi1) := pS1 in
  let '(sslo1, sshi1) := ps1 in
  let '(sSlo2, sShi2) := pS2 in
  let '(sslo2, sshi2) := ps2 in
  let dy := y2 - y1 in
  andb (zzQlt_bool 0 dy)
  (andb (zzQlt_bool sShi1 sSlo2)
  (andb (zzQlt_bool sslo2 sshi1)
  (andb (zzQlt_bool (1 # 2) ((sSlo2 - sShi1) / dy))
        (zzQlt_bool ((sShi2 - sSlo1) / dy) (3 # 2))))).

Definition jbr_bridge_knot_ok (item : jbr_knot_t) : bool :=
  let '(yp, ps) := item in
  let '(y, pS) := yp in
  let '(sSlo, sShi) := pS in
  let '(sslo, sshi) := ps in
  andb (zzQlt_bool (40 # 100) sSlo)
  (andb (zzQlt_bool sSlo sShi)
  (andb (zzQlt_bool sShi (46 # 100))
  (andb (zzQlt_bool (54 # 100) sslo)
  (andb (zzQlt_bool sslo sshi)
  (andb (zzQlt_bool sshi (60 # 100))
  (andb (Qeq_bool (sSlo + sshi) 1)
        (Qeq_bool (sShi + sslo) 1))))))).

Definition jbr_bridge_step_ok (cur nxt : jbr_knot_t) : bool :=
  let '(yp1, ps1) := cur in
  let '(y1, pS1) := yp1 in
  let '(yp2, ps2) := nxt in
  let '(y2, pS2) := yp2 in
  let '(sSlo1, sShi1) := pS1 in
  let '(sslo1, sshi1) := ps1 in
  let '(sSlo2, sShi2) := pS2 in
  let '(sslo2, sshi2) := ps2 in
  andb (zzQlt_bool y1 y2)
  (andb (zzQlt_bool sShi1 sSlo2)
        (zzQlt_bool sslo2 sshi1)).

Fixpoint jbr_inband_curve_check (lst : list jbr_knot_t) : bool :=
  match lst with
  | [] => true
  | [x] => jbr_band_knot_ok x
  | x :: ((y :: _) as tl) =>
      andb (jbr_band_knot_ok x)
           (andb (jbr_inband_step_ok x y) (jbr_inband_curve_check tl))
  end.

Fixpoint jbr_bridge_curve_check (lst : list jbr_knot_t) : bool :=
  match lst with
  | [] => true
  | [x] => jbr_bridge_knot_ok x
  | x :: ((y :: _) as tl) =>
      andb (jbr_bridge_knot_ok x)
           (andb (jbr_bridge_step_ok x y) (jbr_bridge_curve_check tl))
  end.

(* [unconditional]  Soundness of the recursive step checker: boolean true implies
   the genuine Q-ordered separation, complementarity-consistent shift, and slope bounds. *)
Theorem jbr_inband_step_ok_sound :
  forall cur nxt : jbr_knot_t,
    jbr_inband_step_ok cur nxt = true ->
    let '(yp1, ps1) := cur in
    let '(y1, pS1) := yp1 in
    let '(yp2, ps2) := nxt in
    let '(y2, pS2) := yp2 in
    let '(sSlo1, sShi1) := pS1 in
    let '(sslo1, sshi1) := ps1 in
    let '(sSlo2, sShi2) := pS2 in
    let '(sslo2, sshi2) := ps2 in
    0 < y2 - y1 /\
    sShi1 < sSlo2 /\
    sslo2 < sshi1 /\
    (1 # 2) < (sSlo2 - sShi1) / (y2 - y1) /\
    (sShi2 - sSlo1) / (y2 - y1) < (3 # 2).
Proof.
  intros cur nxt H.
  destruct cur as [[y1 pS1] ps1].
  destruct nxt as [[y2 pS2] ps2].
  destruct pS1 as [sSlo1 sShi1].
  destruct ps1 as [sslo1 sshi1].
  destruct pS2 as [sSlo2 sShi2].
  destruct ps2 as [sslo2 sshi2].
  unfold jbr_inband_step_ok in H. cbv beta iota zeta in H.
  repeat rewrite andb_true_iff in H.
  repeat match goal with | H0 : (_ /\ _) |- _ => destruct H0 end.
  cbv beta iota zeta.
  repeat split; apply jbr_qlt_bool_true; assumption.
Qed.

(* [unconditional]  Structural soundness of the recursive in-band curve checker:
   true implies head knot valid, first step strictly separated with slope in (1/2, 3/2),
   and the tail list recursively passes jbr_inband_curve_check. *)
Theorem jbr_inband_curve_check_sound :
  forall x y : jbr_knot_t,
  forall tl : list jbr_knot_t,
    jbr_inband_curve_check (x :: y :: tl) = true ->
    jbr_band_knot_ok x = true /\
    jbr_inband_step_ok x y = true /\
    jbr_inband_curve_check (y :: tl) = true.
Proof.
  intros x y tl H.
  simpl in H.
  repeat rewrite andb_true_iff in H.
  repeat match goal with | H0 : (_ /\ _) |- _ => destruct H0 end.
  repeat split; assumption.
Qed.

(* [unconditional about recorded coordinates]  Full 29-point in-band push-share curve
   (y in [147/100, 14999/10000]) passes strict Q monotonicity, exact complementarity == 1,
   (44/100, 48/100)/(52/100, 56/100) bounds, and all 28 consecutive slope enclosures in (1/2, 3/2). *)
Theorem jbr_in_band_curve_29pt_strict_monotonic :
  @zzId bool true (jbr_inband_curve_check jbr_in_band_curve).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional about recorded coordinates]  8-point bridge curve below 147/100
   passes strict Q monotonicity and exact complementarity == 1. *)
Theorem jbr_bridge_curve_8pt_strict_monotonic :
  @zzId bool true (jbr_bridge_curve_check jbr_bridge_curve).
Proof. vm_compute. exact zz_id_refl. Qed.

(* ============================================================ *)
(*  Section 4.  Assumption audit (all 32 theorems).              *)
(* ============================================================ *)

Print Assumptions jbr_qlt_bool_true.
Print Assumptions jbr_qeq_bool_true.
Print Assumptions jbr_qeq_sym.
Print Assumptions jbr_pos_inv_pos.
Print Assumptions jbr_pos_inv_nonneg.
Print Assumptions jbr_div_mul_cancel.
Print Assumptions jbr_mul_div_cancel.
Print Assumptions jbr_lt_eq_trans.
Print Assumptions jbr_eq_lt_trans.
Print Assumptions jbr_lt_of_sub_pos.
Print Assumptions jbr_sub_diff_lt.
Print Assumptions jbr_lt_compat_eq.
Print Assumptions jbr_div_lt_cancel_pos.
Print Assumptions jbr_div_lt_cancel_nz.
Print Assumptions jbr_channel_decomp_and_unification.
Print Assumptions jbr_ablation_deficit_via_decomp.
Print Assumptions jbr_flip_point_share_via_decomp.
Print Assumptions jbr_secant_crossing_consumes_decomp.
Print Assumptions jbr_share_diff_ident.
Print Assumptions jbr_share_bounds_and_cross_mul_mono.
Print Assumptions jbr_scale_homogeneity_and_sign_equiv.
Print Assumptions jbr_grid_unit_width_bound.
Print Assumptions jbr_grid_1e4_resolution.
Print Assumptions jbr_bisect_strict_narrowing.
Print Assumptions jbr_dyadic_doubling_nesting.
Print Assumptions jbr_refinement_ladder_nesting.
Print Assumptions jbr_crossing_convexity_drift.
Print Assumptions jbr_refined_flip_push_shares.
Print Assumptions jbr_inband_step_ok_sound.
Print Assumptions jbr_inband_curve_check_sound.
Print Assumptions jbr_in_band_curve_29pt_strict_monotonic.
Print Assumptions jbr_bridge_curve_8pt_strict_monotonic.
