(* ===================================================================== *)
(* hya_kwin_a.v - k-window anchors k = 7..11: Cauchy engine extension     *)
(* to the frozen-table window [7, 11] (per-anchor bounds, the same seven- *)
(* point scan, all-Z releases, the cross-anchor bites, the window theorem). *)
(*                                                                        *)
(* Mission. The per-row quartic-channel road (the shape that survives the *)
(*   rt-2 global-shape negative, since it claims no global polynomial) is *)
(*   extended from row 7 (hya_sp_c.v M_7_nz) to the five-anchor window    *)
(*   k = 7..11. Each anchor k pins (UAk, UBk) = frozen-table row k, computes *)
(*   its own Cauchy bound cb_k (floor 3, nonzero remainder), runs the same *)
(*   7-point sweep over [-3,3], and releases M_k_nz : forall n : Z,       *)
(*   M UAk UBk n <> 0; the T2 face (planb3_g1_calib.v:36-129, cap n <= 40) is *)
(*   bitten per anchor, and the window theorem closes the block: forall   *)
(*   n : nat, 7 <= n <= 11 -> linformR (ftA n) (ftB n) (Z.of_nat n) <> 0. *)
(*   Honesty note: k-window = engine extension, supply faces only; no     *)
(*   normality, distribution, or rate claim; per-pin accumulation is not  *)
(*   the universal statement. Release: M_8..M_11_nz (first cast) plus the *)
(*   first cross-anchor window theorem; anchor 7 re-derives the row-7     *)
(*   release; downgrade: no divisor list cast, rows 12..40 stay open.     *)
(* Dependencies. Rocq Stdlib only (ZArith, Lia, List); self-contained, no *)
(*   Require of any live or cross-window module.                          *)
(* Constructivity. Zero axiom, admit, Hypothesis carrier, Parameter,      *)
(*   Variable, Section, Coq.Reals, classical logic; six in-file Fail Check *)
(*   negative controls; every statement closes under the assumption audit. *)
(* Build. coqc (Rocq 9.3) -Q <module root> "" hya_kwin_a.v (Stdlib        *)
(*   closure; the assumption audit rides the in-file Print Assumptions).  *)
(* References. hya_sp_c.v (the engine faces, verbatim with line anchors); *)
(*   hya_limb2_nonzero.v (frozen rows); planb3_g1_calib.v (the T2 channel). *)
(* ===================================================================== *)

From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.

Open Scope Z_scope.

(* ============================== *)
(* Section A. The kernel quartic family and the Cauchy engine (verbatim *)
(* copies from hya_sp_c.v; sp line anchors given).     *)
(* ============================== *)

Definition D1 (j : Z) : Z := 8 * j + 1.            (* sp :84 *)
Definition D4 (j : Z) : Z := 8 * j + 4.            (* sp :85 *)
Definition D5 (j : Z) : Z := 8 * j + 5.            (* sp :86 *)
Definition D6 (j : Z) : Z := 8 * j + 6.            (* sp :87 *)

(* the odd part of the BBP block denominator (sp :90) *)
Definition D_odd (j : Z) : Z := D1 j * (2 * j + 1) * D5 j * (4 * j + 3).

(* the block numerator with BBP weights (4, -2, -1, -1) (sp :93-95) *)
Definition p_bbp (j : Z) : Z :=
  4 * D4 j * D5 j * D6 j - 2 * D1 j * D5 j * D6 j
  - D1 j * D4 j * D6 j - D1 j * D4 j * D5 j.

(* the kernel quartic: A-channel plus B-channel (sp :98) *)
Definition M (a b n : Z) : Z := 8 * a * D_odd n + b * p_bbp n.

(* canonical family spots (sp :101-110) *)
Example dodd_0 : D_odd 0 = 15%Z.
Proof. reflexivity. Qed.
Example dodd_1 : D_odd 1 = 2457%Z.
Proof. reflexivity. Qed.
Example pbbp_0 : p_bbp 0 = 376%Z.
Proof. reflexivity. Qed.
Example pbbp_1 : p_bbp 1 = 2544%Z.
Proof. reflexivity. Qed.
Example pbbp_2 : p_bbp 2 = 6632%Z.
Proof. reflexivity. Qed.

(* [unconditional] the explicit quartic expansion (sp :113-119 verbatim) *)
Theorem M_expand : forall a b n : Z,
  M a b n = 4096 * a * (n * n * n * n)
          + 8192 * a * (n * n * n)
          + (5696 * a + 960 * b) * (n * n)
          + (1552 * a + 1208 * b) * n
          + (120 * a + 376 * b).
Proof. intros a b n. unfold M, D_odd, p_bbp, D1, D4, D5, D6. ring. Qed.

(* the W face: the quartic splits as M a b r = r * W a b r + c0 (sp :122) *)
Definition W (a b r : Z) : Z :=
  4096 * a * (r * r * r) + 8192 * a * (r * r)
  + (5696 * a + 960 * b) * r + (1552 * a + 1208 * b).

Lemma M_split : forall a b r : Z,
  M a b r = r * W a b r + (120 * a + 376 * b).
(* [unconditional] sp :126-129 verbatim *)
Proof. intros a b r. unfold M, W, D_odd, p_bbp, D1, D4, D5, D6. ring. Qed.

Theorem root_divides : forall a b r : Z,
  M a b r = 0 -> (r | (120 * a + 376 * b)).
(* [unconditional] sp :131-139 verbatim; the per-pin residual carrier *)
Proof.
  intros a b r H. rewrite M_split in H.
  exists (- W a b r)%Z.
  replace ((- W a b r) * r) with (-(W a b r * r)) by ring.
  lia.
Qed.

Lemma abs_ge1 : forall k : Z, k <> 0 -> 1 <= Z.abs k.
(* [unconditional] sp :141-145 verbatim *)
Proof.
  intros k Hk. destruct (Z.abs_spec k) as [[H1 H2] | [H1 H2]]; lia.
Qed.

(* SP-6 discipline: the deterministic monotonicity ladders (sp :149-186  *)
(* verbatim); nia is absent from this piece by construction.            *)
Lemma sq_le_cube : forall x : Z, 1 <= x -> x * x <= x * x * x.
(* [unconditional] *)
Proof.
  intros x Hx.
  assert (Hx0 : 0 <= x) by lia.
  assert (Hxx0 : 0 <= x * x).
  { pose proof (Z.mul_le_mono_nonneg_r 0 x x Hx0 Hx0) as Ht.
    rewrite Z.mul_0_l in Ht. exact Ht. }
  rewrite <- (Z.mul_1_r (x * x)) at 1.
  apply Z.mul_le_mono_nonneg_l; [exact Hxx0 | exact Hx].
Qed.

Lemma one_le_cube : forall x : Z, 1 <= x -> 1 <= x * x * x.
(* [unconditional] *)
Proof.
  intros x Hx.
  assert (Hx0 : 0 <= x) by lia.
  assert (Hx1 : x * 1 <= x * x).
  { apply Z.mul_le_mono_nonneg_l; [exact Hx0 | exact Hx]. }
  rewrite Z.mul_1_r in Hx1.
  assert (Hsq1 : 1 <= x * x) by (eapply Z.le_trans; [exact Hx | exact Hx1]).
  eapply Z.le_trans.
  - exact Hsq1.
  - apply sq_le_cube. exact Hx.
Qed.

Lemma x_le_cube : forall x : Z, 1 <= x -> x <= x * x * x.
(* [unconditional] *)
Proof.
  intros x Hx.
  assert (Hx0 : 0 <= x) by lia.
  assert (Hx1 : x * 1 <= x * x).
  { apply Z.mul_le_mono_nonneg_l; [exact Hx0 | exact Hx]. }
  rewrite Z.mul_1_r in Hx1.
  eapply Z.le_trans.
  - exact Hx1.
  - apply sq_le_cube. exact Hx.
Qed.

(* the Cauchy numerator/denominator (sp :189-193 verbatim) *)
Definition cnum (a b : Z) : Z :=
  8192 * Z.abs a + Z.abs (5696 * a + 960 * b)
  + Z.abs (1552 * a + 1208 * b) + Z.abs (120 * a + 376 * b).

Definition cden (a : Z) : Z := 4096 * Z.abs a.

Lemma cnum_nonneg : forall a b : Z, 0 <= cnum a b.
(* [unconditional] sp :195-197 verbatim *)
Proof. intros a b. unfold cnum. lia. Qed.

Lemma cden_pos : forall a : Z, a <> 0 -> 0 < cden a.
(* [unconditional] sp :199-210 verbatim *)
Proof.
  intros a Ha. unfold cden.
  pose proof (abs_ge1 a Ha) as Hr1.
  assert (Hx0 : 0 <= 4096) by lia.
  pose proof (Z.mul_le_mono_nonneg_l 1 (Z.abs a) 4096 Hx0 Hr1) as Ht.
  rewrite Z.mul_1_r in Ht.
  apply Z.lt_le_trans with (m := 4096%Z).
  - lia.
  - exact Ht.
Qed.

Lemma cauchy_core : forall a b r : Z,
  M a b r = 0 ->
  cden a * (Z.abs r * Z.abs r * Z.abs r * Z.abs r)
  <= cnum a b * (Z.abs r * Z.abs r * Z.abs r).
(* [unconditional] sp :212-324 verbatim (the triangle chain; the N      *)
(* equalities are applied by rewrite, never handed to lia).            *)
Proof.
  intros a b r Hm.
  destruct (Z.eq_dec r 0) as [E | NE].
  - subst r. rewrite Z.abs_0. simpl. lia.
  - pose proof (abs_ge1 r NE) as Hr1.
    assert (Habs4 : Z.abs (4096 * a * (r*r*r*r))
                    = cden a * (Z.abs r * Z.abs r * Z.abs r * Z.abs r)).
    { unfold cden. repeat rewrite Z.abs_mul.
      assert (Ha4 : Z.abs 4096 = 4096) by reflexivity.
      rewrite Ha4. ring. }
    rewrite M_expand in Hm.
    assert (E : 4096 * a * (r*r*r*r)
                = -(8192 * a * (r*r*r) + (5696 * a + 960 * b) * (r*r)
                    + (1552 * a + 1208 * b) * r + (120 * a + 376 * b))).
    { lia. }
    assert (Htri : Z.abs (4096 * a * (r*r*r*r))
                   <= 8192 * Z.abs a * (Z.abs r * Z.abs r * Z.abs r)
                      + Z.abs (5696 * a + 960 * b) * (Z.abs r * Z.abs r)
                      + Z.abs (1552 * a + 1208 * b) * Z.abs r
                      + Z.abs (120 * a + 376 * b)).
    { rewrite E, Z.abs_opp.
      assert (N1 : Z.abs (8192 * a * (r*r*r))
                   = 8192 * Z.abs a * (Z.abs r * Z.abs r * Z.abs r)).
      { repeat rewrite Z.abs_mul.
        assert (Ha8 : Z.abs 8192 = 8192) by reflexivity.
        rewrite Ha8. ring. }
      assert (N2 : Z.abs ((5696 * a + 960 * b) * (r*r))
                   = Z.abs (5696 * a + 960 * b) * (Z.abs r * Z.abs r)).
      { repeat rewrite Z.abs_mul. reflexivity. }
      assert (N3 : Z.abs ((1552 * a + 1208 * b) * r)
                   = Z.abs (1552 * a + 1208 * b) * Z.abs r).
      { repeat rewrite Z.abs_mul. reflexivity. }
      eapply Z.le_trans.
      - apply Z.abs_triangle.
      - eapply Z.le_trans.
        + apply Zplus_le_compat_r. apply Z.abs_triangle.
        + eapply Z.le_trans.
          * apply Zplus_le_compat_r. apply Zplus_le_compat_r.
            apply Z.abs_triangle.
          * rewrite N1, N2, N3. apply Z.le_refl. }
    assert (Hr3 : 1 <= Z.abs r * Z.abs r * Z.abs r)
      by exact (one_le_cube (Z.abs r) Hr1).
    assert (Hr2le3 : Z.abs r * Z.abs r <= Z.abs r * Z.abs r * Z.abs r)
      by exact (sq_le_cube (Z.abs r) Hr1).
    assert (Hr1le3 : Z.abs r <= Z.abs r * Z.abs r * Z.abs r)
      by exact (x_le_cube (Z.abs r) Hr1).
    assert (Hq2 : Z.abs (5696 * a + 960 * b) * (Z.abs r * Z.abs r)
                  <= Z.abs (5696 * a + 960 * b) * (Z.abs r * Z.abs r * Z.abs r)).
    { apply Z.mul_le_mono_nonneg_l; [apply Z.abs_nonneg | exact Hr2le3]. }
    assert (Hq3 : Z.abs (1552 * a + 1208 * b) * Z.abs r
                  <= Z.abs (1552 * a + 1208 * b) * (Z.abs r * Z.abs r * Z.abs r)).
    { apply Z.mul_le_mono_nonneg_l; [apply Z.abs_nonneg | exact Hr1le3]. }
    assert (Hq4 : Z.abs (120 * a + 376 * b)
                  <= Z.abs (120 * a + 376 * b) * (Z.abs r * Z.abs r * Z.abs r)).
    { rewrite <- (Z.mul_1_r (Z.abs (120 * a + 376 * b))) at 1.
      apply Z.mul_le_mono_nonneg_l; [apply Z.abs_nonneg | exact Hr3]. }
    assert (Hstep1 : cden a * (Z.abs r * Z.abs r * Z.abs r * Z.abs r)
                     <= 8192 * Z.abs a * (Z.abs r * Z.abs r * Z.abs r)
                        + Z.abs (5696 * a + 960 * b) * (Z.abs r * Z.abs r)
                        + Z.abs (1552 * a + 1208 * b) * Z.abs r
                        + Z.abs (120 * a + 376 * b)).
    { rewrite <- Habs4. exact Htri. }
    assert (Hstep2 : 8192 * Z.abs a * (Z.abs r * Z.abs r * Z.abs r)
                     + Z.abs (5696 * a + 960 * b) * (Z.abs r * Z.abs r)
                     + Z.abs (1552 * a + 1208 * b) * Z.abs r
                     + Z.abs (120 * a + 376 * b)
                     <= cnum a b * (Z.abs r * Z.abs r * Z.abs r)).
    { unfold cnum.
      replace ((8192 * Z.abs a + Z.abs (5696 * a + 960 * b)
                + Z.abs (1552 * a + 1208 * b) + Z.abs (120 * a + 376 * b))
               * (Z.abs r * Z.abs r * Z.abs r))
        with ((8192 * Z.abs a * (Z.abs r * Z.abs r * Z.abs r)
               + Z.abs (5696 * a + 960 * b) * (Z.abs r * Z.abs r * Z.abs r))
              + Z.abs (1552 * a + 1208 * b) * (Z.abs r * Z.abs r * Z.abs r)
              + Z.abs (120 * a + 376 * b) * (Z.abs r * Z.abs r * Z.abs r))
        by ring.
      assert (Hp12 : 8192 * Z.abs a * (Z.abs r * Z.abs r * Z.abs r)
                     + Z.abs (5696 * a + 960 * b) * (Z.abs r * Z.abs r)
                     <= 8192 * Z.abs a * (Z.abs r * Z.abs r * Z.abs r)
                        + Z.abs (5696 * a + 960 * b) * (Z.abs r * Z.abs r * Z.abs r))
        by (apply Z.add_le_mono; [apply Z.le_refl | exact Hq2]).
      assert (Hp123 : 8192 * Z.abs a * (Z.abs r * Z.abs r * Z.abs r)
                      + Z.abs (5696 * a + 960 * b) * (Z.abs r * Z.abs r)
                      + Z.abs (1552 * a + 1208 * b) * Z.abs r
                      <= 8192 * Z.abs a * (Z.abs r * Z.abs r * Z.abs r)
                         + Z.abs (5696 * a + 960 * b) * (Z.abs r * Z.abs r * Z.abs r)
                         + Z.abs (1552 * a + 1208 * b) * (Z.abs r * Z.abs r * Z.abs r))
        by (apply Z.add_le_mono; [exact Hp12 | exact Hq3]).
      assert (Hp1234 : 8192 * Z.abs a * (Z.abs r * Z.abs r * Z.abs r)
                       + Z.abs (5696 * a + 960 * b) * (Z.abs r * Z.abs r)
                       + Z.abs (1552 * a + 1208 * b) * Z.abs r
                       + Z.abs (120 * a + 376 * b)
                       <= 8192 * Z.abs a * (Z.abs r * Z.abs r * Z.abs r)
                          + Z.abs (5696 * a + 960 * b) * (Z.abs r * Z.abs r * Z.abs r)
                          + Z.abs (1552 * a + 1208 * b) * (Z.abs r * Z.abs r * Z.abs r)
                          + Z.abs (120 * a + 376 * b) * (Z.abs r * Z.abs r * Z.abs r))
        by (apply Z.add_le_mono; [exact Hp123 | exact Hq4]).
      exact Hp1234. }
    replace (cden a * (Z.abs r * Z.abs r * Z.abs r * Z.abs r))
      with ((cden a * Z.abs r) * (Z.abs r * Z.abs r * Z.abs r)) in Hstep1
      by ring.
    replace (cden a * (Z.abs r * Z.abs r * Z.abs r * Z.abs r))
      with ((cden a * Z.abs r) * (Z.abs r * Z.abs r * Z.abs r)) by ring.
    eapply Z.le_trans.
    { exact Hstep1. }
    { exact Hstep2. }
Qed.

Lemma cauchy_mul : forall a b r : Z,
  a <> 0 -> M a b r = 0 -> Z.abs r * cden a <= cnum a b.
(* [unconditional] sp :326-345 verbatim *)
Proof.
  intros a b r Ha Hm.
  destruct (Z.eq_dec r 0) as [E | NE].
  - subst r. rewrite Z.abs_0, Z.mul_0_l. apply cnum_nonneg.
  - pose proof (cauchy_core a b r Hm) as Hc.
    pose proof (abs_ge1 r NE) as Hr1.
    pose proof (one_le_cube (Z.abs r) Hr1) as Hr3le.
    assert (Hr3pos : 0 < Z.abs r * Z.abs r * Z.abs r)
      by (apply Z.lt_le_trans with (m := 1%Z); [lia | exact Hr3le]).
    replace (cden a * (Z.abs r * Z.abs r * Z.abs r * Z.abs r))
      with ((cden a * Z.abs r) * (Z.abs r * Z.abs r * Z.abs r)) in Hc
      by ring.
    replace (Z.abs r * cden a) with (cden a * Z.abs r) by ring.
    apply (proj2 (Z.mul_le_mono_pos_r (cden a * Z.abs r) (cnum a b)
                    (Z.abs r * Z.abs r * Z.abs r) Hr3pos)).
    exact Hc.
Qed.

Lemma cauchy_bound : forall a b r : Z,
  a <> 0 -> M a b r = 0 -> Z.abs r <= cnum a b / cden a.
(* [unconditional] sp :347-358 verbatim (Z.div floor; the integer sweep *)
(* domain is [-floor, floor]).                                         *)
Proof.
  intros a b r Ha Hm.
  pose proof (cauchy_mul a b r Ha Hm) as H.
  apply Z.div_le_lower_bound.
  - apply cden_pos. exact Ha.
  - replace (cden a * Z.abs r) with (Z.abs r * cden a) by ring.
    exact H.
Qed.

(* the scan-domain machinery (sp :361-389 verbatim) *)
Fixpoint zseq (lo : Z) (cnt : nat) : list Z :=
  match cnt with
  | O => nil
  | S c' => lo :: zseq (lo + 1) c'
  end.

Lemma zseq_In : forall cnt : nat, forall lo c : Z,
  lo <= c -> c <= lo + Z.of_nat cnt - 1 -> In c (zseq lo cnt).
(* [unconditional] sp :367-376 verbatim *)
Proof.
  induction cnt as [|cnt IH]; intros lo c H1 H2; simpl.
  - lia.
  - destruct (Z.eq_dec c lo) as [E | NE].
    + left. exact (eq_sym E).
    + right. apply (IH (lo + 1) c); lia.
Qed.

Definition sweepb_gen (a b : Z) (lo : Z) (cnt : nat) : bool :=
  forallb (fun c => negb (Z.eqb (M a b c) 0)) (zseq lo cnt).

Lemma sweepb_gen_sound : forall (a b : Z) (lo : Z) (cnt : nat) (c : Z),
  sweepb_gen a b lo cnt = true -> In c (zseq lo cnt) -> M a b c <> 0.
(* [unconditional] sp :381-389 verbatim *)
Proof.
  intros a b lo cnt c Hs Hin.
  pose proof (proj1 (forallb_forall _ _) Hs) as Hall.
  specialize (Hall c Hin). cbv beta in Hall.
  intro Hz. rewrite Hz in Hall. simpl in Hall. discriminate Hall.
Qed.

(* the campaign linform face (hya_limb2_nonzero.v :100-101 verbatim shape;    *)
(* sp :403-404) *)
Definition lfsf (A B : nat -> Z) (p : Z) (q n : nat) : Z :=
  A n * Z.of_nat q + B n * p.

(* the pinned-row carrier face (sp :407-408 linformR verbatim) *)
Definition linformR (a b n : Z) : Z :=
  a * n * (8 * D_odd n) + b * n * p_bbp n.

Lemma linformR_eq : forall a b n : Z, linformR a b n = n * M a b n.
(* [unconditional] sp :410-412 verbatim *)
Proof. intros a b n. unfold linformR, M. ring. Qed.

(* ============================== *)
(* Section B. The window pins: frozen-table rows 7..11 (the earlier delivery  *)
(* :112-118 tA and :160-166 tB bytes; identical to                      *)
(* ConstructiveWorld_Live/planb3_g1_calib.v:36-129 rows, the T2 frozen   *)
(* calibration channel). The window table ftA/ftB carries exactly rows   *)
(* 7..11 and returns 0 outside: the cap is THIS module's dispatch          *)
(* boundary, not an absence claim (cross-check NC4 pairs the cap with the    *)
(* nonzero source row 12). [unconditional]                              *)
(* ============================== *)

Definition UA7 : Z := 1347172462953838057496096076267520.
Definition UB7 : Z := (-428818313352773146987517929596000)%Z.
Definition UA8 : Z := 68100481825849942917038479960850196070400.
Definition UB8 : Z := (-21677056619047600469847519849617811672000)%Z.
Definition UA9 : Z := 268291249986503741300139391472573324642484224.
Definition UB9 : Z := (-85399757247310936434547446993881556250886400)%Z.
Definition UA10 : Z := 1354133153103621265219656119343503679599270690816.
Definition UB10 : Z := (-431033969842111272679713625800004336371600806400)%Z.
Definition UA11 : Z := 1776717192655809973715531712942507171769967540923531264.
Definition UB11 : Z := (-565546647375054955941962293513669761210560446724169600)%Z.

(* the window table face (rows 7..11 verbatim, default 0 outside; the   *)
(* sp :470-492 shape at the window rows) *)
Definition ftA (k : nat) : Z :=
  match k with
  | 7%nat => 1347172462953838057496096076267520%Z
  | 8%nat => 68100481825849942917038479960850196070400%Z
  | 9%nat => 268291249986503741300139391472573324642484224%Z
  | 10%nat => 1354133153103621265219656119343503679599270690816%Z
  | 11%nat => 1776717192655809973715531712942507171769967540923531264%Z
  | _ => 0%Z
  end.

Definition ftB (k : nat) : Z :=
  match k with
  | 7%nat => (-428818313352773146987517929596000)%Z
  | 8%nat => (-21677056619047600469847519849617811672000)%Z
  | 9%nat => (-85399757247310936434547446993881556250886400)%Z
  | 10%nat => (-431033969842111272679713625800004336371600806400)%Z
  | 11%nat => (-565546647375054955941962293513669761210560446724169600)%Z
  | _ => 0%Z
  end.

(* ============================== *)
(* Section C. The T2 cross-anchor bites and the per-anchor faces. For   *)
(* each anchor: the pin IS frozen-table row k (the sp :495-498 cross     *)
(* bite shape), the pin is nonzero, the constant-term face c0_k =       *)
(* 120*UAk + 376*UBk, the per-anchor Cauchy bound cb_k (floor, with its *)
(* remainder face; all five read floor 3, the SAME [-3,3] scan domain), *)
(* and the 7-point sweep is zero-free. [unconditional]                  *)
(* ============================== *)

(* T2 bites: pin = frozen-table row (5 anchors x 2 channels) *)
Example cross_tA_7 : ftA 7%nat = UA7.
Proof. reflexivity. Qed.
Example cross_tB_7 : ftB 7%nat = UB7.
Proof. reflexivity. Qed.
Example cross_tA_8 : ftA 8%nat = UA8.
Proof. reflexivity. Qed.
Example cross_tB_8 : ftB 8%nat = UB8.
Proof. reflexivity. Qed.
Example cross_tA_9 : ftA 9%nat = UA9.
Proof. reflexivity. Qed.
Example cross_tB_9 : ftB 9%nat = UB9.
Proof. reflexivity. Qed.
Example cross_tA_10 : ftA 10%nat = UA10.
Proof. reflexivity. Qed.
Example cross_tB_10 : ftB 10%nat = UB10.
Proof. reflexivity. Qed.
Example cross_tA_11 : ftA 11%nat = UA11.
Proof. reflexivity. Qed.
Example cross_tB_11 : ftB 11%nat = UB11.
Proof. reflexivity. Qed.

(* pin nonzero (needed by the Cauchy bound; sp :501-502 shape) *)
Example ua7_nz : UA7 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Example ua8_nz : UA8 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Example ua9_nz : UA9 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Example ua10_nz : UA10 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Example ua11_nz : UA11 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.

(* the constant-term faces c0_k = 120*UAk + 376*UBk (cross-check CHECK4     *)
(* parity; SP-3 downgrade: no divisor list is cast, the sweep carries   *)
(* statement-level completeness) *)
Definition c0_7 : Z := 425009733817863632224787624006400.
Definition c0_8 : Z := 21484530340095373381950131845726339776000.
Definition c0_9 : Z := 84641273391536856626886907009333806764820480.
Definition c0_10 : Z := 427205711800713298786411020418811076190579691520.
Definition c0_11 : Z := 560523705676533411685983191961030397225376942535982080.

Example m0_7_lit : 120 * UA7 + 376 * UB7 = c0_7.
Proof. vm_compute. reflexivity. Qed.
Example m0_8_lit : 120 * UA8 + 376 * UB8 = c0_8.
Proof. vm_compute. reflexivity. Qed.
Example m0_9_lit : 120 * UA9 + 376 * UB9 = c0_9.
Proof. vm_compute. reflexivity. Qed.
Example m0_10_lit : 120 * UA10 + 376 * UB10 = c0_10.
Proof. vm_compute. reflexivity. Qed.
Example m0_11_lit : 120 * UA11 + 376 * UB11 = c0_11.
Proof. vm_compute. reflexivity. Qed.

Example M_7_0 : M UA7 UB7 0 = c0_7.
Proof. vm_compute. reflexivity. Qed.
Example M_8_0 : M UA8 UB8 0 = c0_8.
Proof. vm_compute. reflexivity. Qed.
Example M_9_0 : M UA9 UB9 0 = c0_9.
Proof. vm_compute. reflexivity. Qed.
Example M_10_0 : M UA10 UB10 0 = c0_10.
Proof. vm_compute. reflexivity. Qed.
Example M_11_0 : M UA11 UB11 0 = c0_11.
Proof. vm_compute. reflexivity. Qed.

(* the per-anchor Cauchy bound computations: floor 3 at every anchor    *)
(* (cross-check CHECK5/CB parity), each with its nonzero remainder face so  *)
(* the floor is documented, not assumed *)
Example cb_7 : cnum UA7 UB7 / cden UA7 = 3%Z.
Proof. vm_compute. reflexivity. Qed.
Example cb_7_rem : cnum UA7 UB7 mod cden UA7
                   = 3317034509615503238190980748655101440%Z.
Proof. vm_compute. reflexivity. Qed.
Example cb_8 : cnum UA8 UB8 / cden UA8 = 3%Z.
Proof. vm_compute. reflexivity. Qed.
Example cb_8_rem : cnum UA8 UB8 mod cden UA8
                   = 167678344495323917629257815934474128648780800%Z.
Proof. vm_compute. reflexivity. Qed.
Example cb_9 : cnum UA9 UB9 / cden UA9 = 3%Z.
Proof. vm_compute. reflexivity. Qed.
Example cb_9_rem : cnum UA9 UB9 mod cden UA9
                   = 660591987518681219244567383745825239127953379328%Z.
Proof. vm_compute. reflexivity. Qed.
Example cb_10 : cnum UA10 UB10 / cden UA10 = 3%Z.
Proof. vm_compute. reflexivity. Qed.
Example cb_10_rem : cnum UA10 UB10 mod cden UA10
                    = 3334173257676717702101523358456733007919461248868352%Z.
Proof. vm_compute. reflexivity. Qed.
Example cb_11 : cnum UA11 UB11 / cden UA11 = 3%Z.
Proof. vm_compute. reflexivity. Qed.
Example cb_11_rem : cnum UA11 UB11 mod cden UA11
                    = 4374667983447670426080867690049107593511668017435506833408%Z.
Proof. vm_compute. reflexivity. Qed.

(* the shared sweep geometry: 7 points over [-3,3] (sp :521-522 shape) *)
Example sweep_len_kwin : length (zseq (-3) 7) = 7%nat.
Proof. reflexivity. Qed.

(* the per-anchor sweep blocks: 7 points, zero-free (cross check         *)
(* CHECK5/SWEEP parity; sp :525-526 shape) *)
Example sweepb_7_true : sweepb_gen UA7 UB7 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.
Example sweepb_8_true : sweepb_gen UA8 UB8 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.
Example sweepb_9_true : sweepb_gen UA9 UB9 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.
Example sweepb_10_true : sweepb_gen UA10 UB10 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.
Example sweepb_11_true : sweepb_gen UA11 UB11 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.

(* ============================== *)
(* Section D. The per-anchor release theorems (sp Section D shape; the  *)
(* mechanical per-anchor re-enumeration of the sp :533-546 proof road). *)
(* [unconditional]                                                      *)
(* ============================== *)

Theorem M_7_nz : forall n : Z, M UA7 UB7 n <> 0.
(* [unconditional] window re-derivation of the row-7 release            *)
(* (hya_sp_c.v :533-546 record stands independently). *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA7 UB7 n ua7_nz Hz) as Hcb.
  rewrite cb_7 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA7 UB7 (-3) 7 n sweepb_7_true Hin Hz).
Qed.

Theorem M_8_nz : forall n : Z, M UA8 UB8 n <> 0.
(* [unconditional] the row-8 release: first cast of M_8_nz (zero-hit    *)
(* repo-wide before this delivery, the earlier verdict 4.6-2).           *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA8 UB8 n ua8_nz Hz) as Hcb.
  rewrite cb_8 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA8 UB8 (-3) 7 n sweepb_8_true Hin Hz).
Qed.

Theorem M_9_nz : forall n : Z, M UA9 UB9 n <> 0.
(* [unconditional] the row-9 release. *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA9 UB9 n ua9_nz Hz) as Hcb.
  rewrite cb_9 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA9 UB9 (-3) 7 n sweepb_9_true Hin Hz).
Qed.

Theorem M_10_nz : forall n : Z, M UA10 UB10 n <> 0.
(* [unconditional] the row-10 release. *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA10 UB10 n ua10_nz Hz) as Hcb.
  rewrite cb_10 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA10 UB10 (-3) 7 n sweepb_10_true Hin Hz).
Qed.

Theorem M_11_nz : forall n : Z, M UA11 UB11 n <> 0.
(* [unconditional] the row-11 release. *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA11 UB11 n ua11_nz Hz) as Hcb.
  rewrite cb_11 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA11 UB11 (-3) 7 n sweepb_11_true Hin Hz).
Qed.

(* the per-anchor integer-root residual faces (SP-3 downgrade carrier) *)
Lemma root_div_7 : forall r : Z, M UA7 UB7 r = 0 -> (r | c0_7).
(* [unconditional] root_divides instantiation; residual face only *)
Proof. intros r H. exact (root_divides UA7 UB7 r H). Qed.
Lemma root_div_8 : forall r : Z, M UA8 UB8 r = 0 -> (r | c0_8).
(* [unconditional] *)
Proof. intros r H. exact (root_divides UA8 UB8 r H). Qed.
Lemma root_div_9 : forall r : Z, M UA9 UB9 r = 0 -> (r | c0_9).
(* [unconditional] *)
Proof. intros r H. exact (root_divides UA9 UB9 r H). Qed.
Lemma root_div_10 : forall r : Z, M UA10 UB10 r = 0 -> (r | c0_10).
(* [unconditional] *)
Proof. intros r H. exact (root_divides UA10 UB10 r H). Qed.
Lemma root_div_11 : forall r : Z, M UA11 UB11 r = 0 -> (r | c0_11).
(* [unconditional] *)
Proof. intros r H. exact (root_divides UA11 UB11 r H). Qed.

(* the carrier-face generators (sp :554-577 verbatim shapes) *)
Lemma linformR_nz_nat_gen : forall a b : Z,
  (forall n : Z, M a b n <> 0) ->
  forall n : nat, (1 <= n)%nat -> linformR a b (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof.
  intros a b Hm n Hn Hz. rewrite linformR_eq in Hz.
  destruct (Z.eq_dec (Z.of_nat n) 0) as [E0 | NE0].
  - change (Z.of_nat n = 0) with (Z.of_nat n = Z.of_nat 0) in E0.
    apply Nat2Z.inj in E0. lia.
  - destruct (proj1 (Z.mul_eq_0 _ _) Hz) as [Hc | Hc].
    + exact (NE0 Hc).
    + exact (Hm (Z.of_nat n) Hc).
Qed.

Lemma linformR_nz_z_gen : forall a b : Z,
  (forall n : Z, M a b n <> 0) ->
  forall n : Z, n <> 0 -> linformR a b n <> 0.
(* [unconditional] *)
Proof.
  intros a b Hm n Hn Hz. rewrite linformR_eq in Hz.
  destruct (proj1 (Z.mul_eq_0 _ _) Hz) as [Hc | Hc].
  - exact (Hn Hc).
  - exact (Hm n Hc).
Qed.

Corollary linform_7_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA7 UB7 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA7 UB7 M_7_nz). Qed.

Corollary linform_7_nz_z : forall n : Z, n <> 0 -> linformR UA7 UB7 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA7 UB7 M_7_nz). Qed.

Corollary linform_8_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA8 UB8 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA8 UB8 M_8_nz). Qed.

Corollary linform_8_nz_z : forall n : Z, n <> 0 -> linformR UA8 UB8 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA8 UB8 M_8_nz). Qed.

Corollary linform_9_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA9 UB9 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA9 UB9 M_9_nz). Qed.

Corollary linform_9_nz_z : forall n : Z, n <> 0 -> linformR UA9 UB9 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA9 UB9 M_9_nz). Qed.

Corollary linform_10_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA10 UB10 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA10 UB10 M_10_nz). Qed.

Corollary linform_10_nz_z : forall n : Z, n <> 0 -> linformR UA10 UB10 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA10 UB10 M_10_nz). Qed.

Corollary linform_11_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA11 UB11 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA11 UB11 M_11_nz). Qed.

Corollary linform_11_nz_z : forall n : Z, n <> 0 -> linformR UA11 UB11 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA11 UB11 M_11_nz). Qed.

(* ============================== *)
(* Section E. The T2 cross-anchor window theorem: through the window    *)
(* table face (the T2 frozen-channel row face), the carrier face        *)
(* linformR (ftA n) (ftB n) (Z.of_nat n) is nonzero for every window    *)
(* row n in [7, 11]. This is the cross-anchor bite: one statement       *)
(* closing all five anchors through the table face, via the ten T2      *)
(* bites of Section C. [unconditional]                                  *)
(* ============================== *)

Lemma window_row_7 : linformR (ftA 7%nat) (ftB 7%nat) (Z.of_nat 7%nat) <> 0.
(* [unconditional] *)
Proof.
  change (ftA 7%nat) with UA7. change (ftB 7%nat) with UB7.
  apply linform_7_nz_nat. lia.
Qed.

Lemma window_row_8 : linformR (ftA 8%nat) (ftB 8%nat) (Z.of_nat 8%nat) <> 0.
(* [unconditional] *)
Proof.
  change (ftA 8%nat) with UA8. change (ftB 8%nat) with UB8.
  apply linform_8_nz_nat. lia.
Qed.

Lemma window_row_9 : linformR (ftA 9%nat) (ftB 9%nat) (Z.of_nat 9%nat) <> 0.
(* [unconditional] *)
Proof.
  change (ftA 9%nat) with UA9. change (ftB 9%nat) with UB9.
  apply linform_9_nz_nat. lia.
Qed.

Lemma window_row_10 : linformR (ftA 10%nat) (ftB 10%nat) (Z.of_nat 10%nat) <> 0.
(* [unconditional] *)
Proof.
  change (ftA 10%nat) with UA10. change (ftB 10%nat) with UB10.
  apply linform_10_nz_nat. lia.
Qed.

Lemma window_row_11 : linformR (ftA 11%nat) (ftB 11%nat) (Z.of_nat 11%nat) <> 0.
(* [unconditional] *)
Proof.
  change (ftA 11%nat) with UA11. change (ftB 11%nat) with UB11.
  apply linform_11_nz_nat. lia.
Qed.

Theorem window_linform_nz : forall n : nat,
  (7 <= n)%nat -> (n <= 11)%nat ->
  linformR (ftA n) (ftB n) (Z.of_nat n) <> 0.
(* [unconditional] the T2 cross-anchor window theorem: the whole block  *)
(* [7, 11] through the table face. Honest scope: rows 12..40 stay in    *)
(* the dispatcher window (the earlier verdict 4.10-2); the rt-2      *)
(* global-shape negative STANDS for any global polynomial shape; the    *)
(* limb-2 body stays conjecture-layer; clear is not regular.            *)
Proof.
  intros n Hlo Hhi.
  destruct (Nat.eq_dec n 7) as [E7 | NE7].
  { subst n. exact window_row_7. }
  destruct (Nat.eq_dec n 8) as [E8 | NE8].
  { subst n. exact window_row_8. }
  destruct (Nat.eq_dec n 9) as [E9 | NE9].
  { subst n. exact window_row_9. }
  destruct (Nat.eq_dec n 10) as [E10 | NE10].
  { subst n. exact window_row_10. }
  destruct (Nat.eq_dec n 11) as [E11 | NE11].
  { subst n. exact window_row_11. }
  exfalso. lia.
Qed.

(* ============================== *)
(* Section F. In-piece negative controls (each command must fail; the   *)
(* compile stays rc 0 because Fail catches the failure). External cross-check        *)
(* controls: NC1 toy-root detector, NC2 narrow-bound traps (five, one   *)
(* per anchor), NC3 transcription guard (three-way literal compare),    *)
(* NC4 window-cap honesty pair (cross-check, nc_fired=7).         *)
(* ============================== *)

(* NCA1: the row-7 constant term is c0_7, not zero *)
Fail Check (eq_refl : Z.eqb (M UA7 UB7 0) 0 = true).

(* NCA2: the row-11 constant term is c0_11, not zero (window bracket) *)
Fail Check (eq_refl : Z.eqb (M UA11 UB11 0) 0 = true).

(* NCA3: the row-7 Cauchy bound is 3, not 2 (a too-narrow domain claim) *)
Fail Check (eq_refl : (cnum UA7 UB7 / cden UA7) = 2%Z).

(* NCA4: the row-11 Cauchy bound is 3, not 2 (window bracket) *)
Fail Check (eq_refl : (cnum UA11 UB11 / cden UA11) = 2%Z).

(* NCA5: 3 sits inside the sweep and is not a row-9 root *)
Fail Check (eq_refl : Z.eqb (M UA9 UB9 3) 0 = true).

(* NCA6: window-cap honesty: claiming the window table holds a nonzero  *)
(* row 12 must fail (rows 12..40 are the dispatcher window; this is the *)
(* in-file mirror of cross-check NC4) *)
Fail Check (eq_refl : Z.eqb (ftA 12%nat) 0 = false).

(* ============================== *)
(* Section G. Assumption audit: assumptions printed for every load-      *)
(* bearing statement.                                                   *)
(* ============================== *)

Print Assumptions M_expand.
Print Assumptions M_split.
Print Assumptions root_divides.
Print Assumptions cauchy_mul.
Print Assumptions cauchy_bound.
Print Assumptions zseq_In.
Print Assumptions sweepb_gen_sound.
Print Assumptions linformR_eq.
Print Assumptions M_7_nz.
Print Assumptions M_8_nz.
Print Assumptions M_9_nz.
Print Assumptions M_10_nz.
Print Assumptions M_11_nz.
Print Assumptions root_div_7.
Print Assumptions root_div_8.
Print Assumptions root_div_9.
Print Assumptions root_div_10.
Print Assumptions root_div_11.
Print Assumptions linform_7_nz_nat.
Print Assumptions linform_7_nz_z.
Print Assumptions linform_8_nz_nat.
Print Assumptions linform_8_nz_z.
Print Assumptions linform_9_nz_nat.
Print Assumptions linform_9_nz_z.
Print Assumptions linform_10_nz_nat.
Print Assumptions linform_10_nz_z.
Print Assumptions linform_11_nz_nat.
Print Assumptions linform_11_nz_z.
Print Assumptions window_linform_nz.
