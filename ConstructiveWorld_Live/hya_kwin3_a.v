(* ===================================================================== *)
(* Mission. k-window module A, third window, anchors k = 31..34 (batch    *)
(*   RED32-054). Cauchy engine extension to the frozen-table window       *)
(*   [31, 34]: per-anchor cb_k bound computation, the SAME [-3,3]         *)
(*   seven-point scan, all-Z M_nz releases, the T2 cross-anchor bite      *)
(*   through the frozen-table face, and the window theorem. The per-row   *)
(*   quartic-channel road extends from the certified windows k = 7..20    *)
(*   (RED32-050) and k = 21..30 (RED32-053); each anchor pins the         *)
(*   frozen-table bytes (UAk, UBk), computes cb_k = cnum/cden (floor 3,   *)
(*   nonzero remainder), runs the 7-point sweep, releases M_k_nz : forall *)
(*   n : Z, M UAk UBk n <> 0; the window theorem closes the whole block   *)
(*   through the table face. E-a: engine extension, supply faces only;    *)
(*   clear is not regular; rows 35..40 stay in the dispatcher window; no  *)
(*   upgrade is claimed.                                                  *)
(* Dependencies. Rocq Stdlib (ZArith, Lia, List) only; self-contained, no *)
(*   local or LIVE Require (frozen-table bytes pasted verbatim).          *)
(* Constructivity. Zero axioms, zero admits, zero Hypothesis carrier,     *)
(*   zero Parameter, zero Variable, zero Section, zero Coq.Reals, zero    *)
(*   classical logic; every face [unconditional]; six in-file Fail Check  *)
(*   faces plus the battery controls (nc_fired = 8).                      *)
(* Build. bash cpu_guard.sh -Direct -- coqc.exe -Q ConstructiveWorld_Live *)
(*   "" -o [mint-tree]/wave-red32-054/hya_kwin3_a.vo hya_kwin3_a.v        *)
(*   (Rocq 9.3.0; cwd = wave-red32-054/s1; .vo lands in wave-red32-054.)  *)
(* References. SHARED-BRIEF-PI-NORM-[batch].md :26/:37 (main wall;        *)
(*   limb-2 conjecture-layer); RED32-053 and RED32-050 verdicts (release  *)
(*   ledgers, dispatcher window D-1); engine chain wave-red32-053/s1/     *)
(*   hya_kwin2_a.v via wave-red32-050/s1/hya_kwin_a.v via                 *)
(*   wave-red32-040/s3/hya_sp_c.v (verbatim); frozen rows                 *)
(*   wave-red32-010/hya_limb2_nonzero.v + planb3_g1_calib.v (T2);         *)
(*   generator work/gen_kwin3_a.py; cleaned in batch SETCI-RSI-W5CLEAN-001. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.

Open Scope Z_scope.

(* ============================== *)
(* Section A. The kernel quartic family and the Cauchy engine (verbatim *)
(* copies from wave-red32-053/s1/hya_kwin2_a.v :101-425; kwin2_a itself  *)
(* carries the wave-red32-050/s1/hya_kwin_a.v :97-415 anchors, which are *)
(* themselves the wave-red32-040/s3/hya_sp_c.v faces).                   *)
(* ============================== *)

Definition D1 (j : Z) : Z := 8 * j + 1.            (* kwin2_a :107 *)
Definition D4 (j : Z) : Z := 8 * j + 4.            (* kwin2_a :108 *)
Definition D5 (j : Z) : Z := 8 * j + 5.            (* kwin2_a :109 *)
Definition D6 (j : Z) : Z := 8 * j + 6.            (* kwin2_a :110 *)

(* the odd part of the BBP block denominator (kwin2_a :113) *)
Definition D_odd (j : Z) : Z := D1 j * (2 * j + 1) * D5 j * (4 * j + 3).

(* the block numerator with BBP weights (4, -2, -1, -1) (kwin2_a :116-118) *)
Definition p_bbp (j : Z) : Z :=
  4 * D4 j * D5 j * D6 j - 2 * D1 j * D5 j * D6 j
  - D1 j * D4 j * D6 j - D1 j * D4 j * D5 j.

(* the kernel quartic: A-channel plus B-channel (kwin2_a :121) *)
Definition M (a b n : Z) : Z := 8 * a * D_odd n + b * p_bbp n.

(* canonical family spots (kwin2_a :124-133) *)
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

(* [unconditional] the explicit quartic expansion (kwin2_a :136-142) *)
Theorem M_expand : forall a b n : Z,
  M a b n = 4096 * a * (n * n * n * n)
          + 8192 * a * (n * n * n)
          + (5696 * a + 960 * b) * (n * n)
          + (1552 * a + 1208 * b) * n
          + (120 * a + 376 * b).
Proof. intros a b n. unfold M, D_odd, p_bbp, D1, D4, D5, D6. ring. Qed.

(* the W face: the quartic splits as M a b r = r * W a b r + c0 (kwin2_a :145) *)
Definition W (a b r : Z) : Z :=
  4096 * a * (r * r * r) + 8192 * a * (r * r)
  + (5696 * a + 960 * b) * r + (1552 * a + 1208 * b).

Lemma M_split : forall a b r : Z,
  M a b r = r * W a b r + (120 * a + 376 * b).
(* [unconditional] kwin2_a :149-152 *)
Proof. intros a b r. unfold M, W, D_odd, p_bbp, D1, D4, D5, D6. ring. Qed.

Theorem root_divides : forall a b r : Z,
  M a b r = 0 -> (r | (120 * a + 376 * b)).
(* [unconditional] kwin2_a :154-162; the per-pin residual carrier *)
Proof.
  intros a b r H. rewrite M_split in H.
  exists (- W a b r)%Z.
  replace ((- W a b r) * r) with (-(W a b r * r)) by ring.
  lia.
Qed.

Lemma abs_ge1 : forall k : Z, k <> 0 -> 1 <= Z.abs k.
(* [unconditional] kwin2_a :164-168 *)
Proof.
  intros k Hk. destruct (Z.abs_spec k) as [[H1 H2] | [H1 H2]]; lia.
Qed.

(* SP-6 discipline: the deterministic monotonicity ladders (kwin2_a *)
(* :170-209; nia is absent from this piece by construction). *)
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

(* the Cauchy numerator/denominator (kwin2_a :212-216) *)
Definition cnum (a b : Z) : Z :=
  8192 * Z.abs a + Z.abs (5696 * a + 960 * b)
  + Z.abs (1552 * a + 1208 * b) + Z.abs (120 * a + 376 * b).

Definition cden (a : Z) : Z := 4096 * Z.abs a.

Lemma cnum_nonneg : forall a b : Z, 0 <= cnum a b.
(* [unconditional] kwin2_a :218-220 *)
Proof. intros a b. unfold cnum. lia. Qed.

Lemma cden_pos : forall a : Z, a <> 0 -> 0 < cden a.
(* [unconditional] kwin2_a :222-233 *)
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
(* [unconditional] kwin2_a :235-347 (the triangle chain; the N equalities *)
(* are applied by rewrite, never handed to lia).                         *)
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
(* [unconditional] kwin2_a :349-368 *)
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
(* [unconditional] kwin2_a :370-381 (Z.div floor; the integer sweep      *)
(* domain is [-floor, floor]).                                          *)
Proof.
  intros a b r Ha Hm.
  pose proof (cauchy_mul a b r Ha Hm) as H.
  apply Z.div_le_lower_bound.
  - apply cden_pos. exact Ha.
  - replace (cden a * Z.abs r) with (Z.abs r * cden a) by ring.
    exact H.
Qed.

(* the scan-domain machinery (kwin2_a :384-402) *)
Fixpoint zseq (lo : Z) (cnt : nat) : list Z :=
  match cnt with
  | O => nil
  | S c' => lo :: zseq (lo + 1) c'
  end.

Lemma zseq_In : forall cnt : nat, forall lo c : Z,
  lo <= c -> c <= lo + Z.of_nat cnt - 1 -> In c (zseq lo cnt).
(* [unconditional] kwin2_a :390-399 *)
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
(* [unconditional] kwin2_a :404-412 *)
Proof.
  intros a b lo cnt c Hs Hin.
  pose proof (proj1 (forallb_forall _ _) Hs) as Hall.
  specialize (Hall c Hin). cbv beta in Hall.
  intro Hz. rewrite Hz in Hall. simpl in Hall. discriminate Hall.
Qed.

(* the linform face (wave-red32-010 :100-101 verbatim shape;             *)
(* kwin2_a :416-417) *)
Definition lfsf (A B : nat -> Z) (p : Z) (q n : nat) : Z :=
  A n * Z.of_nat q + B n * p.

(* the pinned-row carrier face (kwin2_a :420-421 linformR verbatim) *)
Definition linformR (a b n : Z) : Z :=
  a * n * (8 * D_odd n) + b * n * p_bbp n.

Lemma linformR_eq : forall a b n : Z, linformR a b n = n * M a b n.
(* [unconditional] kwin2_a :423-425 *)
Proof. intros a b n. unfold linformR, M. ring. Qed.

(* ============================== *)
(* Section B. The window pins: frozen-table rows 31..34 (wave-red32-010 *)
(* :142-145 tA and :190-193 tB bytes; identical to                      *)
(* ConstructiveWorld_Live/planb3_g1_calib.v planb3_g1_A/planb3_g1_B     *)
(* rows 31..34, the T2 frozen calibration channel; the literals below   *)
(* were emitted mechanically by work/gen_kwin3_a.py and re-verified     *)
(* three-way by battery CHECK1). The window table ftA/ftB carries       *)
(* exactly rows 31..34 and returns 0 outside: the cap is this module's   *)
(* dispatch boundary, not an absence claim (battery NC4 pairs the cap   *)
(* with the nonzero source rows 30 and 35).                             *)
(* [unconditional]                                                      *)
(* ============================== *)

Definition UA31 : Z := 8591532171427925282196533428706762892766511756009713197014634575674036449236674414998242071403033700905885363906182178376756218246431489859664058962149376.
Definition UB31 : Z := (-2734769627631598821117568807818745574357185564657008041060980283272165889750824589636108966220830374086762703455590488456095424042729815183628529994825600)%Z.
Definition UA32 : Z := 26195995308106949482816677843770427333451688283634290258971193956093934229934646421506192895037006766368490866692578615609531482744822228721058536562539468454625280.
Definition UB32 : Z := (-8338444284994637534960319276024321652475312114213849289616907972201088157850354057363598152867944851317269892371232137139089683981030696201913103888011613510880000)%Z.
Definition UA33 : Z := 1420082619729031959407497245743265351607414289126267755503010260384438349409012869780222176329181523393093004170834352250789618600493314200742354994965807941246831820800.
Definition UB33 : Z := (-452026337057527452208468016023084109998383805993371780053562331581631862246719564449135952360744915585527400362952927756574984525236467089108829809572662819871605120000)%Z.
Definition UA34 : Z := 57037255337609047056804830254977874865808615925691797385929445223401048110294934726129819280430309247318016866611297607712381903833854838501388901250763175102304107888640.
Definition UB34 : Z := (-18155522254750142742390463072182798709188830341406333016772160013003887120858285187924515587682443938351863998959128852679804408829693941266911132985362116684235123968000)%Z.

(* the window table face (rows 31..34 verbatim, default 0 outside; the  *)
(* kwin2_a :449-465 shape at the window rows) *)
Definition ftA (k : nat) : Z :=
  match k with
  | 31%nat => 8591532171427925282196533428706762892766511756009713197014634575674036449236674414998242071403033700905885363906182178376756218246431489859664058962149376%Z
  | 32%nat => 26195995308106949482816677843770427333451688283634290258971193956093934229934646421506192895037006766368490866692578615609531482744822228721058536562539468454625280%Z
  | 33%nat => 1420082619729031959407497245743265351607414289126267755503010260384438349409012869780222176329181523393093004170834352250789618600493314200742354994965807941246831820800%Z
  | 34%nat => 57037255337609047056804830254977874865808615925691797385929445223401048110294934726129819280430309247318016866611297607712381903833854838501388901250763175102304107888640%Z
  | _ => 0%Z
  end.

Definition ftB (k : nat) : Z :=
  match k with
  | 31%nat => (-2734769627631598821117568807818745574357185564657008041060980283272165889750824589636108966220830374086762703455590488456095424042729815183628529994825600)%Z
  | 32%nat => (-8338444284994637534960319276024321652475312114213849289616907972201088157850354057363598152867944851317269892371232137139089683981030696201913103888011613510880000)%Z
  | 33%nat => (-452026337057527452208468016023084109998383805993371780053562331581631862246719564449135952360744915585527400362952927756574984525236467089108829809572662819871605120000)%Z
  | 34%nat => (-18155522254750142742390463072182798709188830341406333016772160013003887120858285187924515587682443938351863998959128852679804408829693941266911132985362116684235123968000)%Z
  | _ => 0%Z
  end.

(* ============================== *)
(* Section C. The T2 cross-anchor bites and the per-anchor faces. For   *)
(* each anchor: the pin IS frozen-table row k (the kwin2_a :477-492     *)
(* cross bite shape), the pin is nonzero, the constant-term face c0_k = *)
(* 120*UAk + 376*UBk, the per-anchor Cauchy bound cb_k (floor, with its *)
(* remainder face; all four read floor 3, the SAME [-3,3] scan domain), *)
(* and the 7-point sweep is zero-free. [unconditional]                  *)
(* ============================== *)

(* T2 bites: pin = frozen-table row (4 anchors x 2 channels) *)
Example cross_tA_31 : ftA 31%nat = UA31.
Proof. reflexivity. Qed.
Example cross_tB_31 : ftB 31%nat = UB31.
Proof. reflexivity. Qed.
Example cross_tA_32 : ftA 32%nat = UA32.
Proof. reflexivity. Qed.
Example cross_tB_32 : ftB 32%nat = UB32.
Proof. reflexivity. Qed.
Example cross_tA_33 : ftA 33%nat = UA33.
Proof. reflexivity. Qed.
Example cross_tB_33 : ftB 33%nat = UB33.
Proof. reflexivity. Qed.
Example cross_tA_34 : ftA 34%nat = UA34.
Proof. reflexivity. Qed.
Example cross_tB_34 : ftB 34%nat = UB34.
Proof. reflexivity. Qed.

(* pin nonzero (needed by the Cauchy bound; kwin2_a :495-502 shape) *)
Example ua31_nz : UA31 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Example ua32_nz : UA32 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Example ua33_nz : UA33 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Example ua34_nz : UA34 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.

(* the constant-term faces c0_k = 120*UAk + 376*UBk (battery CHECK4     *)
(* parity; SP-3 downgrade: no divisor list is cast, the sweep carries   *)
(* statement-level completeness) *)
Definition c0_31 : Z := 2710480581869877123378139704963211173679638410130560202827562570549999362090884096612077269331823452083467169439837745718866749505368274115359797403499520.
Definition c0_32 : Z := 8264385814850224792921293467306338683485239091707498180585877183662960240424445012030241926093547868925424471526150308846056752511125674607697325612369534464153600.
Definition c0_33 : Z := 448011633853513098515695464512216833497403641644341360221794571439021724314988140751543071861694547012857964029821433622560050570286078584162590996575732677896293376000.
Definition c0_34 : Z := 17994272727031975677765515456612669242033702714234472005201261918664215792676936475960452683038188857861160384723264317879370740097658703808082147595425139004086334668800.

Example m0_31_lit : 120 * UA31 + 376 * UB31 = c0_31.
Proof. vm_compute. reflexivity. Qed.
Example m0_32_lit : 120 * UA32 + 376 * UB32 = c0_32.
Proof. vm_compute. reflexivity. Qed.
Example m0_33_lit : 120 * UA33 + 376 * UB33 = c0_33.
Proof. vm_compute. reflexivity. Qed.
Example m0_34_lit : 120 * UA34 + 376 * UB34 = c0_34.
Proof. vm_compute. reflexivity. Qed.

Example M_31_0 : M UA31 UB31 0 = c0_31.
Proof. vm_compute. reflexivity. Qed.
Example M_32_0 : M UA32 UB32 0 = c0_32.
Proof. vm_compute. reflexivity. Qed.
Example M_33_0 : M UA33 UB33 0 = c0_33.
Proof. vm_compute. reflexivity. Qed.
Example M_34_0 : M UA34 UB34 0 = c0_34.
Proof. vm_compute. reflexivity. Qed.

(* the per-anchor Cauchy bound computations: floor 3 at every anchor    *)
(* (battery CHECK5/CB parity), each with its nonzero remainder face so  *)
(* the floor is documented, not assumed *)
Example cb_31 : cnum UA31 UB31 / cden UA31 = 3%Z.
Proof. vm_compute. reflexivity. Qed.
Example cb_31_rem : cnum UA31 UB31 mod cden UA31
                   = 21154239332217384122423962331637639443967346389176353124172750490961057238376300929839986847564933797687332593110005885016439587337619184993669820617316431872%Z.
Proof. vm_compute. reflexivity. Qed.
Example cb_32 : cnum UA32 UB32 / cden UA32 = 3%Z.
Proof. vm_compute. reflexivity. Qed.
Example cb_32_rem : cnum UA32 UB32 mod cden UA32
                   = 64500294387099580818837117666610963951156730045491365134568332743059784526774862369235269451665034437806567509625702673392542855493316241237636595341527596011855196160%Z.
Proof. vm_compute. reflexivity. Qed.
Example cb_33 : cnum UA33 UB33 / cden UA33 = 3%Z.
Proof. vm_compute. reflexivity. Qed.
Example cb_33_rem : cnum UA33 UB33 mod cden UA33
                   = 3496555330279042732762988355309238254623571151574010287549587000434210821710635537962285098143346879292618603123617752351856871428612551790136122507975269370006270292377600%Z.
Proof. vm_compute. reflexivity. Qed.
Example cb_34 : cnum UA34 UB34 / cden UA34 = 3%Z.
Proof. vm_compute. reflexivity. Qed.
Example cb_34_rem : cnum UA34 UB34 mod cden UA34
                   = 140438250848572438833224066538654566644749406920325849852092769697886340581421548905816801030503834478057409174200141971217491173281631644993522562577735884090044885637038080%Z.
Proof. vm_compute. reflexivity. Qed.

(* the shared sweep geometry: 7 points over [-3,3] (kwin2_a :555-556    *)
(* shape) *)
Example sweep_len_kwin3 : length (zseq (-3) 7) = 7%nat.
Proof. reflexivity. Qed.

(* the per-anchor sweep batteries: 7 points, zero-free (battery         *)
(* CHECK5/SWEEP parity; kwin2_a :560-567 shape) *)
Example sweepb_31_true : sweepb_gen UA31 UB31 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.
Example sweepb_32_true : sweepb_gen UA32 UB32 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.
Example sweepb_33_true : sweepb_gen UA33 UB33 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.
Example sweepb_34_true : sweepb_gen UA34 UB34 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.

(* ============================== *)
(* Section D. The per-anchor release theorems (kwin2_a Section D shape; *)
(* the mechanical per-anchor re-enumeration of the kwin2_a :575-626     *)
(* proof road). [unconditional]                                         *)
(* ============================== *)

Theorem M_31_nz : forall n : Z, M UA31 UB31 n <> 0.
(* [unconditional] the row-31 release: first cast (rows 31..40 were    *)
(* the dispatcher window remaining after wave-red32-053 released        *)
(* 21..30, 053 verdict 4.2 D-1).                                        *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA31 UB31 n ua31_nz Hz) as Hcb.
  rewrite cb_31 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA31 UB31 (-3) 7 n sweepb_31_true Hin Hz).
Qed.

Theorem M_32_nz : forall n : Z, M UA32 UB32 n <> 0.
(* [unconditional] the row-32 release: first cast. *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA32 UB32 n ua32_nz Hz) as Hcb.
  rewrite cb_32 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA32 UB32 (-3) 7 n sweepb_32_true Hin Hz).
Qed.

Theorem M_33_nz : forall n : Z, M UA33 UB33 n <> 0.
(* [unconditional] the row-33 release: first cast. *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA33 UB33 n ua33_nz Hz) as Hcb.
  rewrite cb_33 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA33 UB33 (-3) 7 n sweepb_33_true Hin Hz).
Qed.

Theorem M_34_nz : forall n : Z, M UA34 UB34 n <> 0.
(* [unconditional] the row-34 release: first cast. *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA34 UB34 n ua34_nz Hz) as Hcb.
  rewrite cb_34 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA34 UB34 (-3) 7 n sweepb_34_true Hin Hz).
Qed.

(* the per-anchor integer-root residual faces (SP-3 downgrade carrier;  *)
(* kwin2_a :630-641 shape) *)
Lemma root_div_31 : forall r : Z, M UA31 UB31 r = 0 -> (r | c0_31).
(* [unconditional] root_divides instantiation; residual face only *)
Proof. intros r H. exact (root_divides UA31 UB31 r H). Qed.
Lemma root_div_32 : forall r : Z, M UA32 UB32 r = 0 -> (r | c0_32).
(* [unconditional] *)
Proof. intros r H. exact (root_divides UA32 UB32 r H). Qed.
Lemma root_div_33 : forall r : Z, M UA33 UB33 r = 0 -> (r | c0_33).
(* [unconditional] *)
Proof. intros r H. exact (root_divides UA33 UB33 r H). Qed.
Lemma root_div_34 : forall r : Z, M UA34 UB34 r = 0 -> (r | c0_34).
(* [unconditional] *)
Proof. intros r H. exact (root_divides UA34 UB34 r H). Qed.

(* the carrier-face generators (kwin2_a :644-667 verbatim shapes) *)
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

Corollary linform_31_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA31 UB31 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA31 UB31 M_31_nz). Qed.

Corollary linform_31_nz_z : forall n : Z, n <> 0 -> linformR UA31 UB31 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA31 UB31 M_31_nz). Qed.

Corollary linform_32_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA32 UB32 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA32 UB32 M_32_nz). Qed.

Corollary linform_32_nz_z : forall n : Z, n <> 0 -> linformR UA32 UB32 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA32 UB32 M_32_nz). Qed.

Corollary linform_33_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA33 UB33 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA33 UB33 M_33_nz). Qed.

Corollary linform_33_nz_z : forall n : Z, n <> 0 -> linformR UA33 UB33 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA33 UB33 M_33_nz). Qed.

Corollary linform_34_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA34 UB34 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA34 UB34 M_34_nz). Qed.

Corollary linform_34_nz_z : forall n : Z, n <> 0 -> linformR UA34 UB34 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA34 UB34 M_34_nz). Qed.

(* ============================== *)
(* Section E. The T2 cross-anchor window theorem: through the window    *)
(* table face (the T2 frozen-channel row face), the carrier face        *)
(* linformR (ftA n) (ftB n) (Z.of_nat n) is nonzero for every window    *)
(* row n in [31, 34]. This is the cross-anchor bite: one statement      *)
(* closing all four anchors through the table face, via the eight T2    *)
(* bites of Section C. [unconditional]                                  *)
(* ============================== *)

Lemma window_row_31 : linformR (ftA 31%nat) (ftB 31%nat) (Z.of_nat 31%nat) <> 0.
(* [unconditional] *)
Proof.
  change (ftA 31%nat) with UA31. change (ftB 31%nat) with UB31.
  apply linform_31_nz_nat. lia.
Qed.

Lemma window_row_32 : linformR (ftA 32%nat) (ftB 32%nat) (Z.of_nat 32%nat) <> 0.
(* [unconditional] *)
Proof.
  change (ftA 32%nat) with UA32. change (ftB 32%nat) with UB32.
  apply linform_32_nz_nat. lia.
Qed.

Lemma window_row_33 : linformR (ftA 33%nat) (ftB 33%nat) (Z.of_nat 33%nat) <> 0.
(* [unconditional] *)
Proof.
  change (ftA 33%nat) with UA33. change (ftB 33%nat) with UB33.
  apply linform_33_nz_nat. lia.
Qed.

Lemma window_row_34 : linformR (ftA 34%nat) (ftB 34%nat) (Z.of_nat 34%nat) <> 0.
(* [unconditional] *)
Proof.
  change (ftA 34%nat) with UA34. change (ftB 34%nat) with UB34.
  apply linform_34_nz_nat. lia.
Qed.

Theorem window3_linform_nz : forall n : nat,
  (31 <= n)%nat -> (n <= 34)%nat ->
  linformR (ftA n) (ftB n) (Z.of_nat n) <> 0.
(* [unconditional] the T2 cross-anchor window theorem for the third      *)
(* window: the whole block [31, 34] through the table face. Honest       *)
(* scope: rows 35..40 stay in the dispatcher window (wave-red32-053     *)
(* verdict 4.2 D-1 slice); rows 1..30 ride their own casts; the          *)
(* rt-2 global-shape negative STANDS for any global polynomial shape;   *)
(* the limb-2 body stays conjecture-layer; clear is not regular.        *)
Proof.
  intros n Hlo Hhi.
  destruct (Nat.eq_dec n 31) as [E31 | NE31].
  { subst n. exact window_row_31. }
  destruct (Nat.eq_dec n 32) as [E32 | NE32].
  { subst n. exact window_row_32. }
  destruct (Nat.eq_dec n 33) as [E33 | NE33].
  { subst n. exact window_row_33. }
  destruct (Nat.eq_dec n 34) as [E34 | NE34].
  { subst n. exact window_row_34. }
  exfalso. lia.
Qed.

(* ============================== *)
(* Section F. In-piece negative controls (each command must fail; the   *)
(* compile stays rc 0 because Fail catches the failure). Battery        *)
(* controls: NC1 toy-root detector, NC2 narrow-bound traps (four, one   *)
(* per anchor), NC3 transcription guard (three-way literal compare),    *)
(* NC4 window-cap honesty pair (battery_kwin3_a.py, nc_fired=8).        *)
(* ============================== *)

(* NCA1: the row-31 constant term is c0_31, not zero *)
Fail Check (eq_refl : Z.eqb (M UA31 UB31 0) 0 = true).

(* NCA2: the row-34 constant term is c0_34, not zero (window bracket) *)
Fail Check (eq_refl : Z.eqb (M UA34 UB34 0) 0 = true).

(* NCA3: the row-31 Cauchy bound is 3, not 2 (a too-narrow domain claim) *)
Fail Check (eq_refl : (cnum UA31 UB31 / cden UA31) = 2%Z).

(* NCA4: the row-34 Cauchy bound is 3, not 2 (window bracket) *)
Fail Check (eq_refl : (cnum UA34 UB34 / cden UA34) = 2%Z).

(* NCA5: 3 sits inside the sweep and is not a row-32 root *)
Fail Check (eq_refl : Z.eqb (M UA32 UB32 3) 0 = true).

(* NCA6: window-cap honesty: claiming the window table holds a nonzero  *)
(* row 35 must fail (rows 35..40 are the dispatcher window; this is the *)
(* in-file mirror of battery NC4) *)
Fail Check (eq_refl : Z.eqb (ftA 35%nat) 0 = false).

(* ============================== *)
(* Section G. Four-proof face: assumptions printed for every load-      *)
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
Print Assumptions M_31_nz.
Print Assumptions M_32_nz.
Print Assumptions M_33_nz.
Print Assumptions M_34_nz.
Print Assumptions root_div_31.
Print Assumptions root_div_32.
Print Assumptions root_div_33.
Print Assumptions root_div_34.
Print Assumptions linform_31_nz_nat.
Print Assumptions linform_31_nz_z.
Print Assumptions linform_32_nz_nat.
Print Assumptions linform_32_nz_z.
Print Assumptions linform_33_nz_nat.
Print Assumptions linform_33_nz_z.
Print Assumptions linform_34_nz_nat.
Print Assumptions linform_34_nz_z.
Print Assumptions window3_linform_nz.
