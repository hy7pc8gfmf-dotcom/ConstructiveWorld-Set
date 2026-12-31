(* ===================================================================== *)
(* Mission. k-window module A, second window, anchors k = 21..24 (batch   *)
(*   RED32-053). Cauchy engine extension to the frozen-table window       *)
(*   [21, 24]: per-anchor cb_k bound computation, the SAME [-3,3]         *)
(*   seven-point scan, all-Z M_nz releases, the T2 cross-anchor bite      *)
(*   through the frozen-table face, and the window theorem. The per-row   *)
(*   quartic-channel road (it survives the rt-2 global-shape negative by  *)
(*   claiming no global polynomial) extends from the certified window     *)
(*   k = 7..20 (RED32-050) to k = 21..24; each anchor pins the frozen-    *)
(*   table bytes (UAk, UBk) = (tA k, tB k), computes cb_k = cnum UAk UBk  *)
(*   / cden UAk (floor 3, nonzero remainder), runs the 7-point sweep and  *)
(*   releases M_k_nz : forall n : Z, M UAk UBk n <> 0; the window theorem *)
(*   closes the whole block through the table face. E-a: engine           *)
(*   extension, supply faces only; clear is not regular; rows 25..40      *)
(*   stay in the dispatcher window; no upgrade is claimed.                *)
(* Dependencies. Rocq Stdlib (ZArith, Lia, List) only; self-contained, no *)
(*   local or LIVE Require (frozen-table bytes pasted verbatim).          *)
(* Constructivity. Zero axioms, zero admits, zero Hypothesis carrier,     *)
(*   zero Parameter, zero Variable, zero Section, zero Coq.Reals, zero    *)
(*   classical logic; every face [unconditional]; six in-file Fail Check  *)
(*   faces plus the battery controls (nc_fired = 8).                      *)
(* Build. bash cpu_guard.sh -Direct -- coqc.exe -Q ConstructiveWorld_Live *)
(*   "" -o [mint-tree]/wave-red32-053/hya_kwin2_a.vo hya_kwin2_a.v        *)
(*   (Rocq 9.3.0; cwd = wave-red32-053/s1; .vo lands in wave-red32-053.)  *)
(* References. SHARED-BRIEF-PI-NORM-[batch].md :26/:37 (main wall;        *)
(*   limb-2 conjecture-layer); RED32-050 and RED32-017 verdicts (release  *)
(*   ledger D-1; state-A volume); engine chain wave-red32-050/s1/         *)
(*   hya_kwin_a.v via wave-red32-040/s3/hya_sp_c.v (verbatim); frozen     *)
(*   rows wave-red32-010/hya_limb2_nonzero.v + planb3_g1_calib.v (T2);    *)
(*   cleaned in batch SETCI-RSI-W5CLEAN-001.                              *)

From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.

Open Scope Z_scope.

(* ============================== *)
(* Section A. The kernel quartic family and the Cauchy engine (verbatim *)
(* copies from wave-red32-050/s1/hya_kwin_a.v :97-415; s1 itself carries *)
(* the wave-red32-040/s3/hya_sp_c.v line anchors).                       *)
(* ============================== *)

Definition D1 (j : Z) : Z := 8 * j + 1.            (* s1 :97 *)
Definition D4 (j : Z) : Z := 8 * j + 4.            (* s1 :98 *)
Definition D5 (j : Z) : Z := 8 * j + 5.            (* s1 :99 *)
Definition D6 (j : Z) : Z := 8 * j + 6.            (* s1 :100 *)

(* the odd part of the BBP block denominator (s1 :103) *)
Definition D_odd (j : Z) : Z := D1 j * (2 * j + 1) * D5 j * (4 * j + 3).

(* the block numerator with BBP weights (4, -2, -1, -1) (s1 :106-108) *)
Definition p_bbp (j : Z) : Z :=
  4 * D4 j * D5 j * D6 j - 2 * D1 j * D5 j * D6 j
  - D1 j * D4 j * D6 j - D1 j * D4 j * D5 j.

(* the kernel quartic: A-channel plus B-channel (s1 :111) *)
Definition M (a b n : Z) : Z := 8 * a * D_odd n + b * p_bbp n.

(* canonical family spots (s1 :114-123) *)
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

(* [unconditional] the explicit quartic expansion (s1 :126-132) *)
Theorem M_expand : forall a b n : Z,
  M a b n = 4096 * a * (n * n * n * n)
          + 8192 * a * (n * n * n)
          + (5696 * a + 960 * b) * (n * n)
          + (1552 * a + 1208 * b) * n
          + (120 * a + 376 * b).
Proof. intros a b n. unfold M, D_odd, p_bbp, D1, D4, D5, D6. ring. Qed.

(* the W face: the quartic splits as M a b r = r * W a b r + c0 (s1 :135) *)
Definition W (a b r : Z) : Z :=
  4096 * a * (r * r * r) + 8192 * a * (r * r)
  + (5696 * a + 960 * b) * r + (1552 * a + 1208 * b).

Lemma M_split : forall a b r : Z,
  M a b r = r * W a b r + (120 * a + 376 * b).
(* [unconditional] s1 :139-142 *)
Proof. intros a b r. unfold M, W, D_odd, p_bbp, D1, D4, D5, D6. ring. Qed.

Theorem root_divides : forall a b r : Z,
  M a b r = 0 -> (r | (120 * a + 376 * b)).
(* [unconditional] s1 :144-152; the per-pin residual carrier *)
Proof.
  intros a b r H. rewrite M_split in H.
  exists (- W a b r)%Z.
  replace ((- W a b r) * r) with (-(W a b r * r)) by ring.
  lia.
Qed.

Lemma abs_ge1 : forall k : Z, k <> 0 -> 1 <= Z.abs k.
(* [unconditional] s1 :154-158 *)
Proof.
  intros k Hk. destruct (Z.abs_spec k) as [[H1 H2] | [H1 H2]]; lia.
Qed.

(* SP-6 discipline: the deterministic monotonicity ladders (s1 :160-199; *)
(* nia is absent from this piece by construction). *)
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

(* the Cauchy numerator/denominator (s1 :202-206) *)
Definition cnum (a b : Z) : Z :=
  8192 * Z.abs a + Z.abs (5696 * a + 960 * b)
  + Z.abs (1552 * a + 1208 * b) + Z.abs (120 * a + 376 * b).

Definition cden (a : Z) : Z := 4096 * Z.abs a.

Lemma cnum_nonneg : forall a b : Z, 0 <= cnum a b.
(* [unconditional] s1 :208-210 *)
Proof. intros a b. unfold cnum. lia. Qed.

Lemma cden_pos : forall a : Z, a <> 0 -> 0 < cden a.
(* [unconditional] s1 :212-223 *)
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
(* [unconditional] s1 :225-337 (the triangle chain; the N equalities   *)
(* are applied by rewrite, never handed to lia).                       *)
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
(* [unconditional] s1 :339-358 *)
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
(* [unconditional] s1 :360-371 (Z.div floor; the integer sweep domain  *)
(* is [-floor, floor]).                                                *)
Proof.
  intros a b r Ha Hm.
  pose proof (cauchy_mul a b r Ha Hm) as H.
  apply Z.div_le_lower_bound.
  - apply cden_pos. exact Ha.
  - replace (cden a * Z.abs r) with (Z.abs r * cden a) by ring.
    exact H.
Qed.

(* the scan-domain machinery (s1 :374-402) *)
Fixpoint zseq (lo : Z) (cnt : nat) : list Z :=
  match cnt with
  | O => nil
  | S c' => lo :: zseq (lo + 1) c'
  end.

Lemma zseq_In : forall cnt : nat, forall lo c : Z,
  lo <= c -> c <= lo + Z.of_nat cnt - 1 -> In c (zseq lo cnt).
(* [unconditional] s1 :380-389 *)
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
(* [unconditional] s1 :394-402 *)
Proof.
  intros a b lo cnt c Hs Hin.
  pose proof (proj1 (forallb_forall _ _) Hs) as Hall.
  specialize (Hall c Hin). cbv beta in Hall.
  intro Hz. rewrite Hz in Hall. simpl in Hall. discriminate Hall.
Qed.

(* the linform face (wave-red32-010 :100-101 verbatim shape;             *)
(* s1 :406-407) *)
Definition lfsf (A B : nat -> Z) (p : Z) (q n : nat) : Z :=
  A n * Z.of_nat q + B n * p.

(* the pinned-row carrier face (s1 :410-411 linformR verbatim) *)
Definition linformR (a b n : Z) : Z :=
  a * n * (8 * D_odd n) + b * n * p_bbp n.

Lemma linformR_eq : forall a b n : Z, linformR a b n = n * M a b n.
(* [unconditional] s1 :413-415 *)
Proof. intros a b n. unfold linformR, M. ring. Qed.

(* ============================== *)
(* Section B. The window pins: frozen-table rows 21..24 (wave-red32-010 *)
(* :132-135 tA and :180-183 tB bytes; identical to                      *)
(* ConstructiveWorld_Live/planb3_g1_calib.v planb3_g1_A/planb3_g1_B     *)
(* rows 21..24, the T2 frozen calibration channel). The window table    *)
(* ftA/ftB carries exactly rows 21..24 and returns 0 outside: the cap   *)
(* is this module's dispatch boundary, not an absence claim (battery     *)
(* NC4 pairs the cap with the nonzero source rows 20 and 25).            *)
(* [unconditional]                                                      *)
(* ============================== *)

Definition UA21 : Z := 93582581313212057871980534509144957846781696509716280986806704436404513582388637691942668278298840531992576.
Definition UB21 : Z := (-29788260806593865898848505114628722652100360501798926115735278223866946730013574153195184117587843080550400)%Z.
Definition UA22 : Z := 75505894808549900156006593338967784433898887230128370740484357673971125516626757787233315731589076686521499648.
Definition UB22 : Z := (-24034272782714789655893261933494835214358597794218025592815564697690098454432246113337778161565355168942883200)%Z.
Definition UA23 : Z := 35905368589542602951864756898128302039723069154326279828968719819022665707433922857726401589204140418352100021370880.
Definition UB23 : Z := (-11429033789124358542634434098537703815712482078171711397853455522913304179280455352637924979065875962202185750032000)%Z.
Definition UA24 : Z := 2042817629196149685416497407107087467784953419827786579682891948498387455320049076599762319355136978000110193358143488.
Definition UB24 : Z := (-650249047043667501903011677518646171422239149813744956287754460987646925555026933501835616623752037527585629924771200)%Z.

(* the window table face (rows 21..24 verbatim, default 0 outside; the  *)
(* s1 :440-458 shape at the window rows) *)
Definition ftA (k : nat) : Z :=
  match k with
  | 21%nat => 93582581313212057871980534509144957846781696509716280986806704436404513582388637691942668278298840531992576%Z
  | 22%nat => 75505894808549900156006593338967784433898887230128370740484357673971125516626757787233315731589076686521499648%Z
  | 23%nat => 35905368589542602951864756898128302039723069154326279828968719819022665707433922857726401589204140418352100021370880%Z
  | 24%nat => 2042817629196149685416497407107087467784953419827786579682891948498387455320049076599762319355136978000110193358143488%Z
  | _ => 0%Z
  end.

Definition ftB (k : nat) : Z :=
  match k with
  | 21%nat => (-29788260806593865898848505114628722652100360501798926115735278223866946730013574153195184117587843080550400)%Z
  | 22%nat => (-24034272782714789655893261933494835214358597794218025592815564697690098454432246113337778161565355168942883200)%Z
  | 23%nat => (-11429033789124358542634434098537703815712482078171711397853455522913304179280455352637924979065875962202185750032000)%Z
  | 24%nat => (-650249047043667501903011677518646171422239149813744956287754460987646925555026933501835616623752037527585629924771200)%Z
  | _ => 0%Z
  end.

(* ============================== *)
(* Section C. The T2 cross-anchor bites and the per-anchor faces. For   *)
(* each anchor: the pin IS frozen-table row k (the s1 :470-489 cross    *)
(* bite shape), the pin is nonzero, the constant-term face c0_k =       *)
(* 120*UAk + 376*UBk, the per-anchor Cauchy bound cb_k (floor, with its *)
(* remainder face; all four read floor 3, the SAME [-3,3] scan domain), *)
(* and the 7-point sweep is zero-free. [unconditional]                  *)
(* ============================== *)

(* T2 bites: pin = frozen-table row (4 anchors x 2 channels) *)
Example cross_tA_21 : ftA 21%nat = UA21.
Proof. reflexivity. Qed.
Example cross_tB_21 : ftB 21%nat = UB21.
Proof. reflexivity. Qed.
Example cross_tA_22 : ftA 22%nat = UA22.
Proof. reflexivity. Qed.
Example cross_tB_22 : ftB 22%nat = UB22.
Proof. reflexivity. Qed.
Example cross_tA_23 : ftA 23%nat = UA23.
Proof. reflexivity. Qed.
Example cross_tB_23 : ftB 23%nat = UB23.
Proof. reflexivity. Qed.
Example cross_tA_24 : ftA 24%nat = UA24.
Proof. reflexivity. Qed.
Example cross_tB_24 : ftB 24%nat = UB24.
Proof. reflexivity. Qed.

(* pin nonzero (needed by the Cauchy bound; s1 :492-501 shape) *)
Example ua21_nz : UA21 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Example ua22_nz : UA22 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Example ua23_nz : UA23 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Example ua24_nz : UA24 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.

(* the constant-term faces c0_k = 120*UAk + 376*UBk (battery CHECK4     *)
(* parity; SP-3 downgrade: no divisor list is cast, the sweep carries   *)
(* statement-level completeness) *)
Definition c0_21 : Z := 29523694306153366670626217996995224424068032489557498900339920194569659401532641431730965182831865552158720.
Definition c0_22 : Z := 23820810725227108104924713682076091469033696989426865959470594545058043128686395852993299042115658860055874560.
Definition c0_23 : Z := 11327526034353542193223606725219610058875037126590093883347101667317513482619530335308398575727488414230160552473600.
Definition c0_24 : Z := 644473815118981534447298105839535679432490049366285997751356488451250629715762195281286472085671249641026351263247360.

Example m0_21_lit : 120 * UA21 + 376 * UB21 = c0_21.
Proof. vm_compute. reflexivity. Qed.
Example m0_22_lit : 120 * UA22 + 376 * UB22 = c0_22.
Proof. vm_compute. reflexivity. Qed.
Example m0_23_lit : 120 * UA23 + 376 * UB23 = c0_23.
Proof. vm_compute. reflexivity. Qed.
Example m0_24_lit : 120 * UA24 + 376 * UB24 = c0_24.
Proof. vm_compute. reflexivity. Qed.

Example M_21_0 : M UA21 UB21 0 = c0_21.
Proof. vm_compute. reflexivity. Qed.
Example M_22_0 : M UA22 UB22 0 = c0_22.
Proof. vm_compute. reflexivity. Qed.
Example M_23_0 : M UA23 UB23 0 = c0_23.
Proof. vm_compute. reflexivity. Qed.
Example M_24_0 : M UA24 UB24 0 = c0_24.
Proof. vm_compute. reflexivity. Qed.

(* the per-anchor Cauchy bound computations: floor 3 at every anchor    *)
(* (battery CHECK5/CB parity), each with its nonzero remainder face so  *)
(* the floor is documented, not assumed *)
Example cb_21 : cnum UA21 UB21 / cden UA21 = 3%Z.
Proof. vm_compute. reflexivity. Qed.
Example cb_21_rem : cnum UA21 UB21 mod cden UA21
                   = 230420870564855058510449711902306831647726393863215203350400989114398055960421089882307862211450333423759491072%Z.
Proof. vm_compute. reflexivity. Qed.
Example cb_22 : cnum UA22 UB22 / cden UA22 = 3%Z.
Proof. vm_compute. reflexivity. Qed.
Example cb_22_rem : cnum UA22 UB22 mod cden UA22
                   = 185912097854348848425861115046291729882388886228489371954742021718309912222327117367496101430737195368507651987456%Z.
Proof. vm_compute. reflexivity. Qed.
Example cb_23 : cnum UA23 UB23 / cden UA23 = 3%Z.
Proof. vm_compute. reflexivity. Qed.
Example cb_23_rem : cnum UA23 UB23 mod cden UA23
                   = 88406904065451028726039484223995885766801327866086753804246460397550716362634317173369904853132359001005710721844111360%Z.
Proof. vm_compute. reflexivity. Qed.
Example cb_24 : cnum UA24 UB24 / cden UA24 = 3%Z.
Proof. vm_compute. reflexivity. Qed.
Example cb_24_rem : cnum UA24 UB24 mod cden UA24
                   = 5029865707050711645841517808446954334494191192550350519926375106734149975195212059805752500239183008546182710139227559936%Z.
Proof. vm_compute. reflexivity. Qed.

(* the shared sweep geometry: 7 points over [-3,3] (s1 :564-565 shape) *)
Example sweep_len_kwin2 : length (zseq (-3) 7) = 7%nat.
Proof. reflexivity. Qed.

(* the per-anchor sweep batteries: 7 points, zero-free (battery         *)
(* CHECK5/SWEEP parity; s1 :569-578 shape) *)
Example sweepb_21_true : sweepb_gen UA21 UB21 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.
Example sweepb_22_true : sweepb_gen UA22 UB22 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.
Example sweepb_23_true : sweepb_gen UA23 UB23 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.
Example sweepb_24_true : sweepb_gen UA24 UB24 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.

(* ============================== *)
(* Section D. The per-anchor release theorems (s1 Section D shape; the  *)
(* mechanical per-anchor re-enumeration of the s1 :600-651 proof road). *)
(* [unconditional]                                                      *)
(* ============================== *)

Theorem M_21_nz : forall n : Z, M UA21 UB21 n <> 0.
(* [unconditional] the row-21 release: first cast of M_21_nz (rows     *)
(* 21..40 were the dispatcher window, wave-red32-050 verdict 4.2 D-1).  *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA21 UB21 n ua21_nz Hz) as Hcb.
  rewrite cb_21 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA21 UB21 (-3) 7 n sweepb_21_true Hin Hz).
Qed.

Theorem M_22_nz : forall n : Z, M UA22 UB22 n <> 0.
(* [unconditional] the row-22 release: first cast. *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA22 UB22 n ua22_nz Hz) as Hcb.
  rewrite cb_22 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA22 UB22 (-3) 7 n sweepb_22_true Hin Hz).
Qed.

Theorem M_23_nz : forall n : Z, M UA23 UB23 n <> 0.
(* [unconditional] the row-23 release: first cast. *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA23 UB23 n ua23_nz Hz) as Hcb.
  rewrite cb_23 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA23 UB23 (-3) 7 n sweepb_23_true Hin Hz).
Qed.

Theorem M_24_nz : forall n : Z, M UA24 UB24 n <> 0.
(* [unconditional] the row-24 release: first cast. *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA24 UB24 n ua24_nz Hz) as Hcb.
  rewrite cb_24 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA24 UB24 (-3) 7 n sweepb_24_true Hin Hz).
Qed.

(* the per-anchor integer-root residual faces (SP-3 downgrade carrier;  *)
(* s1 :653-668 shape) *)
Lemma root_div_21 : forall r : Z, M UA21 UB21 r = 0 -> (r | c0_21).
(* [unconditional] root_divides instantiation; residual face only *)
Proof. intros r H. exact (root_divides UA21 UB21 r H). Qed.
Lemma root_div_22 : forall r : Z, M UA22 UB22 r = 0 -> (r | c0_22).
(* [unconditional] *)
Proof. intros r H. exact (root_divides UA22 UB22 r H). Qed.
Lemma root_div_23 : forall r : Z, M UA23 UB23 r = 0 -> (r | c0_23).
(* [unconditional] *)
Proof. intros r H. exact (root_divides UA23 UB23 r H). Qed.
Lemma root_div_24 : forall r : Z, M UA24 UB24 r = 0 -> (r | c0_24).
(* [unconditional] *)
Proof. intros r H. exact (root_divides UA24 UB24 r H). Qed.

(* the carrier-face generators (s1 :671-694 verbatim shapes) *)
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

Corollary linform_21_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA21 UB21 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA21 UB21 M_21_nz). Qed.

Corollary linform_21_nz_z : forall n : Z, n <> 0 -> linformR UA21 UB21 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA21 UB21 M_21_nz). Qed.

Corollary linform_22_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA22 UB22 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA22 UB22 M_22_nz). Qed.

Corollary linform_22_nz_z : forall n : Z, n <> 0 -> linformR UA22 UB22 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA22 UB22 M_22_nz). Qed.

Corollary linform_23_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA23 UB23 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA23 UB23 M_23_nz). Qed.

Corollary linform_23_nz_z : forall n : Z, n <> 0 -> linformR UA23 UB23 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA23 UB23 M_23_nz). Qed.

Corollary linform_24_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA24 UB24 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA24 UB24 M_24_nz). Qed.

Corollary linform_24_nz_z : forall n : Z, n <> 0 -> linformR UA24 UB24 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA24 UB24 M_24_nz). Qed.

(* ============================== *)
(* Section E. The T2 cross-anchor window theorem: through the window    *)
(* table face (the T2 frozen-channel row face), the carrier face        *)
(* linformR (ftA n) (ftB n) (Z.of_nat n) is nonzero for every window    *)
(* row n in [21, 24]. This is the cross-anchor bite: one statement      *)
(* closing all four anchors through the table face, via the eight T2    *)
(* bites of Section C. [unconditional]                                  *)
(* ============================== *)

Lemma window_row_21 : linformR (ftA 21%nat) (ftB 21%nat) (Z.of_nat 21%nat) <> 0.
(* [unconditional] *)
Proof.
  change (ftA 21%nat) with UA21. change (ftB 21%nat) with UB21.
  apply linform_21_nz_nat. lia.
Qed.

Lemma window_row_22 : linformR (ftA 22%nat) (ftB 22%nat) (Z.of_nat 22%nat) <> 0.
(* [unconditional] *)
Proof.
  change (ftA 22%nat) with UA22. change (ftB 22%nat) with UB22.
  apply linform_22_nz_nat. lia.
Qed.

Lemma window_row_23 : linformR (ftA 23%nat) (ftB 23%nat) (Z.of_nat 23%nat) <> 0.
(* [unconditional] *)
Proof.
  change (ftA 23%nat) with UA23. change (ftB 23%nat) with UB23.
  apply linform_23_nz_nat. lia.
Qed.

Lemma window_row_24 : linformR (ftA 24%nat) (ftB 24%nat) (Z.of_nat 24%nat) <> 0.
(* [unconditional] *)
Proof.
  change (ftA 24%nat) with UA24. change (ftB 24%nat) with UB24.
  apply linform_24_nz_nat. lia.
Qed.

Theorem window2_linform_nz : forall n : nat,
  (21 <= n)%nat -> (n <= 24)%nat ->
  linformR (ftA n) (ftB n) (Z.of_nat n) <> 0.
(* [unconditional] the T2 cross-anchor window theorem for the second    *)
(* window: the whole block [21, 24] through the table face. Honest      *)
(* scope: rows 25..40 stay in the dispatcher window (wave-red32-050     *)
(* verdict 4.2 D-1); rows 1..20 ride their own casts; the rt-2           *)
(* global-shape negative STANDS for any global polynomial shape; the    *)
(* limb-2 body stays conjecture-layer; clear is not regular.            *)
Proof.
  intros n Hlo Hhi.
  destruct (Nat.eq_dec n 21) as [E21 | NE21].
  { subst n. exact window_row_21. }
  destruct (Nat.eq_dec n 22) as [E22 | NE22].
  { subst n. exact window_row_22. }
  destruct (Nat.eq_dec n 23) as [E23 | NE23].
  { subst n. exact window_row_23. }
  destruct (Nat.eq_dec n 24) as [E24 | NE24].
  { subst n. exact window_row_24. }
  exfalso. lia.
Qed.

(* ============================== *)
(* Section F. In-piece negative controls (each command must fail; the   *)
(* compile stays rc 0 because Fail catches the failure). Battery        *)
(* controls: NC1 toy-root detector, NC2 narrow-bound traps (four, one   *)
(* per anchor), NC3 transcription guard (three-way literal compare),    *)
(* NC4 window-cap honesty pair (battery_kwin2_a.py, nc_fired=8).        *)
(* ============================== *)

(* NCA1: the row-21 constant term is c0_21, not zero *)
Fail Check (eq_refl : Z.eqb (M UA21 UB21 0) 0 = true).

(* NCA2: the row-24 constant term is c0_24, not zero (window bracket) *)
Fail Check (eq_refl : Z.eqb (M UA24 UB24 0) 0 = true).

(* NCA3: the row-21 Cauchy bound is 3, not 2 (a too-narrow domain claim) *)
Fail Check (eq_refl : (cnum UA21 UB21 / cden UA21) = 2%Z).

(* NCA4: the row-24 Cauchy bound is 3, not 2 (window bracket) *)
Fail Check (eq_refl : (cnum UA24 UB24 / cden UA24) = 2%Z).

(* NCA5: 3 sits inside the sweep and is not a row-22 root *)
Fail Check (eq_refl : Z.eqb (M UA22 UB22 3) 0 = true).

(* NCA6: window-cap honesty: claiming the window table holds a nonzero  *)
(* row 25 must fail (rows 25..40 are the dispatcher window; this is the *)
(* in-file mirror of battery NC4) *)
Fail Check (eq_refl : Z.eqb (ftA 25%nat) 0 = false).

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
Print Assumptions M_21_nz.
Print Assumptions M_22_nz.
Print Assumptions M_23_nz.
Print Assumptions M_24_nz.
Print Assumptions root_div_21.
Print Assumptions root_div_22.
Print Assumptions root_div_23.
Print Assumptions root_div_24.
Print Assumptions linform_21_nz_nat.
Print Assumptions linform_21_nz_z.
Print Assumptions linform_22_nz_nat.
Print Assumptions linform_22_nz_z.
Print Assumptions linform_23_nz_nat.
Print Assumptions linform_23_nz_z.
Print Assumptions linform_24_nz_nat.
Print Assumptions linform_24_nz_z.
Print Assumptions window2_linform_nz.
