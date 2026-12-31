(* ===================================================================== *)
(* Mission. k-window module B, generation 2, anchors k = 25..27 (batch    *)
(*   RED32-053). Same-engine extension: the Cauchy [-3,3] seven-point     *)
(*   scan engine of wave-red32-040/s3/hya_sp_c.v (via the RED32-050 s2    *)
(*   byte carrier) is copied verbatim and re-fed with THREE new           *)
(*   frozen-table anchors, rows 25..27. Per row the Cauchy bound reads 3  *)
(*   (cb_25..cb_27, nonzero remainder), the 7-point sweep is zero-free,   *)
(*   so M_25_nz..M_27_nz are unconditional all-Z per-pin statements.      *)
(*   E-a: per-pin all-Z faces only; the family universal over all rows    *)
(*   stays reading-level and is NOT promoted; no normality, distribution, *)
(*   or rate claim; clear is not regular; the rt-2 global-shape negative  *)
(*   stands; slots do not flip.                                           *)
(* Dependencies. Rocq Stdlib (ZArith, Lia, List) only; self-contained, no *)
(*   local or LIVE Require.                                               *)
(* Constructivity. Zero axioms, zero admits, zero Hypothesis carrier,     *)
(*   zero Parameter, zero Variable, zero Section, zero Coq.Reals, zero    *)
(*   classical logic; every face [unconditional]; ten in-file Fail Check  *)
(*   faces plus the four battery controls.                                *)
(* Build. bash cpu_guard.sh -Direct -- coqc.exe -Q ConstructiveWorld_Live *)
(*   "" -o [mint-tree]/wave-red32-053/hya_kwin2_b.vo hya_kwin2_b.v        *)
(*   (Rocq 9.3.0; cwd = wave-red32-053/s2; .vo lands in wave-red32-053.)  *)
(* References. SHARED-BRIEF-PI-NORM-[batch].md :26/:37 (main wall;        *)
(*   limb-2 conjecture-layer); RED32-050 verdict (double ledger R-8/D-1/  *)
(*   D-7); engine chain wave-red32-050/s2/hya_kwin_b.v via                *)
(*   wave-red32-040/s3/hya_sp_c.v (verbatim); frozen rows                 *)
(*   wave-red32-010/hya_limb2_nonzero.v + planb3_g1_calib.v (T2);         *)
(*   battery_kwin2_b.py (3 byte-identical runs, nc_fired = 5); cleaned in *)
(*   batch SETCI-RSI-W5CLEAN-001.                                         *)

From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.

Open Scope Z_scope.

(* ============================== *)
(* Section A. The kernel quartic family and the Cauchy engine (verbatim *)
(* copies from wave-red32-040/s3/hya_sp_c.v :84-389; line anchors given  *)
(* as s3 :N).                                                            *)
(* ============================== *)

Definition D1 (j : Z) : Z := 8 * j + 1.            (* s3 :84 *)
Definition D4 (j : Z) : Z := 8 * j + 4.            (* s3 :85 *)
Definition D5 (j : Z) : Z := 8 * j + 5.            (* s3 :86 *)
Definition D6 (j : Z) : Z := 8 * j + 6.            (* s3 :87 *)

(* the odd part of the BBP block denominator (s3 :90) *)
Definition D_odd (j : Z) : Z := D1 j * (2 * j + 1) * D5 j * (4 * j + 3).

(* the block numerator with BBP weights (4, -2, -1, -1) (s3 :93-95) *)
Definition p_bbp (j : Z) : Z :=
  4 * D4 j * D5 j * D6 j - 2 * D1 j * D5 j * D6 j
  - D1 j * D4 j * D6 j - D1 j * D4 j * D5 j.

(* the kernel quartic: A-channel plus B-channel (s3 :98) *)
Definition M (a b n : Z) : Z := 8 * a * D_odd n + b * p_bbp n.

(* canonical family spots (s3 :101-110) *)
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

(* [unconditional] the explicit quartic expansion (s3 :113-119 verbatim) *)
Theorem M_expand : forall a b n : Z,
  M a b n = 4096 * a * (n * n * n * n)
          + 8192 * a * (n * n * n)
          + (5696 * a + 960 * b) * (n * n)
          + (1552 * a + 1208 * b) * n
          + (120 * a + 376 * b).
Proof. intros a b n. unfold M, D_odd, p_bbp, D1, D4, D5, D6. ring. Qed.

(* the W face: the quartic splits as M a b r = r * W a b r + c0 (s3 :122) *)
Definition W (a b r : Z) : Z :=
  4096 * a * (r * r * r) + 8192 * a * (r * r)
  + (5696 * a + 960 * b) * r + (1552 * a + 1208 * b).

Lemma M_split : forall a b r : Z,
  M a b r = r * W a b r + (120 * a + 376 * b).
(* [unconditional] s3 :126-129 verbatim *)
Proof. intros a b r. unfold M, W, D_odd, p_bbp, D1, D4, D5, D6. ring. Qed.

Theorem root_divides : forall a b r : Z,
  M a b r = 0 -> (r | (120 * a + 376 * b)).
(* [unconditional] s3 :131-139 verbatim; the per-pin residual carrier *)
Proof.
  intros a b r H. rewrite M_split in H.
  exists (- W a b r)%Z.
  replace ((- W a b r) * r) with (-(W a b r * r)) by ring.
  lia.
Qed.

Lemma abs_ge1 : forall k : Z, k <> 0 -> 1 <= Z.abs k.
(* [unconditional] s3 :141-145 verbatim *)
Proof.
  intros k Hk. destruct (Z.abs_spec k) as [[H1 H2] | [H1 H2]]; lia.
Qed.

(* SP-6 discipline: the deterministic monotonicity ladders (s3 :147-186  *)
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

(* the Cauchy numerator/denominator (s3 :189-193 verbatim) *)
Definition cnum (a b : Z) : Z :=
  8192 * Z.abs a + Z.abs (5696 * a + 960 * b)
  + Z.abs (1552 * a + 1208 * b) + Z.abs (120 * a + 376 * b).

Definition cden (a : Z) : Z := 4096 * Z.abs a.

Lemma cnum_nonneg : forall a b : Z, 0 <= cnum a b.
(* [unconditional] s3 :195-197 verbatim *)
Proof. intros a b. unfold cnum. lia. Qed.

Lemma cden_pos : forall a : Z, a <> 0 -> 0 < cden a.
(* [unconditional] s3 :199-210 verbatim *)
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
(* [unconditional] s3 :212-324 verbatim (the triangle chain; the N      *)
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
(* [unconditional] s3 :326-345 verbatim *)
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
(* [unconditional] s3 :347-358 verbatim (Z.div floor; the integer sweep *)
(* domain is [-floor, floor]).                                         *)
Proof.
  intros a b r Ha Hm.
  pose proof (cauchy_mul a b r Ha Hm) as H.
  apply Z.div_le_lower_bound.
  - apply cden_pos. exact Ha.
  - replace (cden a * Z.abs r) with (Z.abs r * cden a) by ring.
    exact H.
Qed.

(* the scan-domain machinery (s3 :361-389 verbatim) *)
Fixpoint zseq (lo : Z) (cnt : nat) : list Z :=
  match cnt with
  | O => nil
  | S c' => lo :: zseq (lo + 1) c'
  end.

Lemma zseq_In : forall cnt : nat, forall lo c : Z,
  lo <= c -> c <= lo + Z.of_nat cnt - 1 -> In c (zseq lo cnt).
(* [unconditional] s3 :367-376 verbatim *)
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
(* [unconditional] s3 :381-389 verbatim *)
Proof.
  intros a b lo cnt c Hs Hin.
  pose proof (proj1 (forallb_forall _ _) Hs) as Hall.
  specialize (Hall c Hin). cbv beta in Hall.
  intro Hz. rewrite Hz in Hall. simpl in Hall. discriminate Hall.
Qed.

(* the linform carrier face (s3 :407-412 verbatim shape) *)
Definition linformR (a b n : Z) : Z :=
  a * n * (8 * D_odd n) + b * n * p_bbp n.

Lemma linformR_eq : forall a b n : Z, linformR a b n = n * M a b n.
(* [unconditional] s3 :410-412 verbatim *)
Proof. intros a b n. unfold linformR, M. ring. Qed.

(* ============================== *)
(* Section B. The three new anchors: frozen-table rows 25..27. The pin   *)
(* literals are the wave-red32-010 frozen-table bytes (double-source     *)
(* parity with ConstructiveWorld_Live/planb3_g1_calib.v re-checked       *)
(* mechanically by battery CHECK1). All three Cauchy bounds read 3 with  *)
(* nonzero remainder (battery CHECK2), so the SAME [-3,3] scan domain as *)
(* the row-7 precedent applies; each 7-point sweep is zero-free.         *)
(* [unconditional] Honest scope: per-pin all-Z faces only; the all-rows  *)
(* universal stays open; the limb-2 body stays conjecture-layer; clear   *)
(* is not regular.                                                       *)
(* ============================== *)

(* the frozen calibration table, rows 1..27 excerpt (wave-red32-010      *)
(* :112-138 and :160-186 verbatim; default 0 outside, as in the canon)   *)
Definition ftA (k : nat) : Z :=
  match k with
  | 1%nat => 22544%Z
  | 2%nat => 3078046528%Z
  | 3%nat => 454517862426880%Z
  | 4%nat => 3999790894987706368%Z
  | 5%nat => 44230049385590737731772416%Z
  | 6%nat => 230743449614622617907786072064%Z
  | 7%nat => 1347172462953838057496096076267520%Z
  | 8%nat => 68100481825849942917038479960850196070400%Z
  | 9%nat => 268291249986503741300139391472573324642484224%Z
  | 10%nat => 1354133153103621265219656119343503679599270690816%Z
  | 11%nat => 1776717192655809973715531712942507171769967540923531264%Z
  | 12%nat => 1130050022478355843389594407333460371479208703173241822248960%Z
  | 13%nat => 788942622564733438898330472232680201581170162461319466868486963200%Z
  | 14%nat => 110069922310893678941469937990244572398332323518748057182206767713484800%Z
  | 15%nat => 1181965522985218301662536739288976383644751764153222479715687163558656737280%Z
  | 16%nat => 282973214779696622016215950187841678662610060256252213156259139196540390987530240%Z
  | 17%nat => 9135196534172422325782160320248118607228037573693091257161666807246722302248151416832%Z
  | 18%nat => 1721813281759225046326104366864833669963917080777214485840375793910051546437923150170685440%Z
  | 19%nat => 198704694658268551223364166453171896837668242425695960964203829860947575310886321039336032698368%Z
  | 20%nat => 93232664665822790411471596328104499563210171013636577034977993606796446907707569624049009266486411264%Z
  | 21%nat => 93582581313212057871980534509144957846781696509716280986806704436404513582388637691942668278298840531992576%Z
  | 22%nat => 75505894808549900156006593338967784433898887230128370740484357673971125516626757787233315731589076686521499648%Z
  | 23%nat => 35905368589542602951864756898128302039723069154326279828968719819022665707433922857726401589204140418352100021370880%Z
  | 24%nat => 2042817629196149685416497407107087467784953419827786579682891948498387455320049076599762319355136978000110193358143488%Z
  | 25%nat => 39244360751755365252131355521311977184648007394141308558501789532992598079067810408961329619526971300701048279398496876888064%Z
  | 26%nat => 64324707124777839274476435336909798957053298472693099313971846140456420534864491679720946998395468155934960711728301969253857230848%Z
  | 27%nat => 696188970746914374073157376089449620919749124109435365931147855249474100420024185478369982505835881001696110751651270480446557958176768%Z
  | _ => 0%Z
  end.

Definition ftB (k : nat) : Z :=
  match k with
  | 1%nat => (-7176)%Z
  | 2%nat => (-979772640)%Z
  | 3%nat => (-144677529057600)%Z
  | 4%nat => (-1273172984542499040)%Z
  | 5%nat => (-14078861985830828248782720)%Z
  | 6%nat => (-73447921184485762996861459680)%Z
  | 7%nat => (-428818313352773146987517929596000)%Z
  | 8%nat => (-21677056619047600469847519849617811672000)%Z
  | 9%nat => (-85399757247310936434547446993881556250886400)%Z
  | 10%nat => (-431033969842111272679713625800004336371600806400)%Z
  | 11%nat => (-565546647375054955941962293513669761210560446724169600)%Z
  | 12%nat => (-359706094037075538479341958504245342201097233184198048155200)%Z
  | 13%nat => (-251128236394121622962055360758345650449968128068472562631791040000)%Z
  | 14%nat => (-35036344443039248439608946386559898932830127241407563578345605396984000)%Z
  | 15%nat => (-376231311094589454491257550691579082748840388718768054022960059926113688000)%Z
  | 16%nat => (-90073171789586584040128154439634526292285251198587670851563782113431083126544000)%Z
  | 17%nat => (-2907823369058982760508610287834447800205543865791839060542143042454658410305905036800)%Z
  | 18%nat => (-548070189746518023261582301593527922531312614122856441062952478601604421453937755271296000)%Z
  | 19%nat => (-63249668740858340766244433286737341213332934478106565182980960778739215992866516997486380339200)%Z
  | 20%nat => (-29676878878389574560264477825441844590152912980892376452653443318779146931314816868512983024539865600)%Z
  | 21%nat => (-29788260806593865898848505114628722652100360501798926115735278223866946730013574153195184117587843080550400)%Z
  | 22%nat => (-24034272782714789655893261933494835214358597794218025592815564697690098454432246113337778161565355168942883200)%Z
  | 23%nat => (-11429033789124358542634434098537703815712482078171711397853455522913304179280455352637924979065875962202185750032000)%Z
  | 24%nat => (-650249047043667501903011677518646171422239149813744956287754460987646925555026933501835616623752037527585629924771200)%Z
  | 25%nat => (-12491868004246872029929818860714750986127110628163495520221535804246755634386345200948156501144509526560801239820272621734400)%Z
  | 26%nat => (-20475190203693702913718055307054413324102300543884982421319526870468701576466553772077669446312003407693677798154543082832316620800)%Z
  | 27%nat => (-221603832040860687713750664979277727543376039495371885653433633572282797331099773233654053680607800915457372516499271835954826664204800)%Z
  | _ => 0%Z
  end.

(* the three anchor pins, rows 25..27 (wave-red32-010 :136-138 and       *)
(* :184-186; = planb3_g1_calib.v :63-65 and :110-112)                    *)
Definition UA25 : Z := 39244360751755365252131355521311977184648007394141308558501789532992598079067810408961329619526971300701048279398496876888064.
Definition UB25 : Z := (-12491868004246872029929818860714750986127110628163495520221535804246755634386345200948156501144509526560801239820272621734400)%Z.

Definition UA26 : Z := 64324707124777839274476435336909798957053298472693099313971846140456420534864491679720946998395468155934960711728301969253857230848.
Definition UB26 : Z := (-20475190203693702913718055307054413324102300543884982421319526870468701576466553772077669446312003407693677798154543082832316620800)%Z.

Definition UA27 : Z := 696188970746914374073157376089449620919749124109435365931147855249474100420024185478369982505835881001696110751651270480446557958176768.
Definition UB27 : Z := (-221603832040860687713750664979277727543376039495371885653433633572282797331099773233654053680607800915457372516499271835954826664204800)%Z.

(* row bites: each pin IS frozen-table row k (s3 :495-498 form) *)
Example cross_tA_25 : ftA 25%nat = UA25.
Proof. reflexivity. Qed.

Example cross_tB_25 : ftB 25%nat = UB25.
Proof. reflexivity. Qed.

Example cross_tA_26 : ftA 26%nat = UA26.
Proof. reflexivity. Qed.

Example cross_tB_26 : ftB 26%nat = UB26.
Proof. reflexivity. Qed.

Example cross_tA_27 : ftA 27%nat = UA27.
Proof. reflexivity. Qed.

Example cross_tB_27 : ftB 27%nat = UB27.
Proof. reflexivity. Qed.

(* pin nonzero (needed by the Cauchy bound; s3 :501-503 form) *)
Example ua25_nz : UA25 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.

Example ua26_nz : UA26 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.

Example ua27_nz : UA27 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.

(* the constant-term faces c0_k = 120*UAk + 376*UBk (battery CHECK4      *)
(* parity; SP-3 downgrade carrier: no divisor list is cast, the sweep    *)
(* carries statement-level completeness)                                 *)
Definition c0_25 : Z := 12380920613819947002150770928690891373967291107482711416917281562331650958871453518852709912900974097264527355397119454433280.

Example m0_25_lit : 120 * UA25 + 376 * UB25 = c0_25.
Proof. vm_compute. reflexivity. Qed.

Example M_25_0 : M UA25 UB25 0 = c0_25.
Proof. vm_compute. reflexivity. Qed.

Definition c0_26 : Z := 20293338384508417379183444976716464983930812222418527260479433558538671432314783265309927994142897419372433301288037165511818280960.

Example m0_26_lit : 120 * UA26 + 376 * UB26 = c0_26.
Proof. vm_compute. reflexivity. Qed.

Example M_26_0 : M UA26 UB26 0 = c0_26.
Proof. vm_compute. reflexivity. Qed.

Definition c0_27 : Z := 219635642266106308408635098525528954060504042872414906046696406758560253909387521550473716791772575991561223994426247334572129240207360.

Example m0_27_lit : 120 * UA27 + 376 * UB27 = c0_27.
Proof. vm_compute. reflexivity. Qed.

Example M_27_0 : M UA27 UB27 0 = c0_27.
Proof. vm_compute. reflexivity. Qed.

(* the Cauchy bounds at rows 25..27 all evaluate to 3 (battery CHECK2    *)
(* parity: floor 3 with nonzero remainder per anchor; the SAME [-3,3]    *)
(* scan domain as the row-7 precedent)                                   *)
Example cb_25 : cnum UA25 UB25 / cden UA25 = 3%Z.
Proof. vm_compute. reflexivity. Qed.

Example cb_26 : cnum UA26 UB26 / cden UA26 = 3%Z.
Proof. vm_compute. reflexivity. Qed.

Example cb_27 : cnum UA27 UB27 / cden UA27 = 3%Z.
Proof. vm_compute. reflexivity. Qed.

Example sweep_len : length (zseq (-3) 7) = 7%nat.
Proof. reflexivity. Qed.

(* the sweep batteries: 7 points each, zero-free (battery CHECK3 parity) *)
Example sweepb_25_true : sweepb_gen UA25 UB25 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.

Example sweepb_26_true : sweepb_gen UA26 UB26 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.

Example sweepb_27_true : sweepb_gen UA27 UB27 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.

(* ============================== *)
(* Section C. The three release theorems (s3 Section D shape verbatim;   *)
(* the mechanical per-pin re-enumeration). [unconditional] Honest scope: *)
(* per-pin all-Z only; the all-rows universal is NOT claimed (per-pin    *)
(* accumulation is not the family universal); the rt-2 global-shape      *)
(* negative STANDS for any global polynomial shape; the limb-2 body      *)
(* stays conjecture-layer; clear is not regular.                         *)
(* ============================== *)

Theorem M_25_nz : forall n : Z, M UA25 UB25 n <> 0.
(* [unconditional] the k-window release, row 25: any integer root       *)
(* satisfies the Cauchy bound 3, hence sits in the 7-point sweep, hence *)
(* is excluded by the battery. Proof shape = s3 M_7_nz :533-546.        *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA25 UB25 n ua25_nz Hz) as Hcb.
  rewrite cb_25 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA25 UB25 (-3) 7 n sweepb_25_true Hin Hz).
Qed.

Theorem M_26_nz : forall n : Z, M UA26 UB26 n <> 0.
(* [unconditional] the k-window release, row 26: any integer root       *)
(* satisfies the Cauchy bound 3, hence sits in the 7-point sweep, hence *)
(* is excluded by the battery. Proof shape = s3 M_7_nz :533-546.        *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA26 UB26 n ua26_nz Hz) as Hcb.
  rewrite cb_26 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA26 UB26 (-3) 7 n sweepb_26_true Hin Hz).
Qed.

Theorem M_27_nz : forall n : Z, M UA27 UB27 n <> 0.
(* [unconditional] the k-window release, row 27: any integer root       *)
(* satisfies the Cauchy bound 3, hence sits in the 7-point sweep, hence *)
(* is excluded by the battery. Proof shape = s3 M_7_nz :533-546.        *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA27 UB27 n ua27_nz Hz) as Hcb.
  rewrite cb_27 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA27 UB27 (-3) 7 n sweepb_27_true Hin Hz).
Qed.

(* the per-pin integer-root residual faces (SP-3 downgrade carrier;     *)
(* s3 :549-551 form) *)
Lemma root_div_25 : forall r : Z, M UA25 UB25 r = 0 -> (r | c0_25).
(* [unconditional] root_divides instantiation; residual face only *)
Proof. intros r H. exact (root_divides UA25 UB25 r H). Qed.

Lemma root_div_26 : forall r : Z, M UA26 UB26 r = 0 -> (r | c0_26).
(* [unconditional] root_divides instantiation; residual face only *)
Proof. intros r H. exact (root_divides UA26 UB26 r H). Qed.

Lemma root_div_27 : forall r : Z, M UA27 UB27 r = 0 -> (r | c0_27).
(* [unconditional] root_divides instantiation; residual face only *)
Proof. intros r H. exact (root_divides UA27 UB27 r H). Qed.

(* the carrier-face generators (s3 :554-577 verbatim shapes) *)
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

Corollary linform_25_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA25 UB25 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA25 UB25 M_25_nz). Qed.

Corollary linform_25_nz_z : forall n : Z, n <> 0 -> linformR UA25 UB25 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA25 UB25 M_25_nz). Qed.

Corollary linform_26_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA26 UB26 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA26 UB26 M_26_nz). Qed.

Corollary linform_26_nz_z : forall n : Z, n <> 0 -> linformR UA26 UB26 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA26 UB26 M_26_nz). Qed.

Corollary linform_27_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA27 UB27 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA27 UB27 M_27_nz). Qed.

Corollary linform_27_nz_z : forall n : Z, n <> 0 -> linformR UA27 UB27 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA27 UB27 M_27_nz). Qed.

(* ============================== *)
(* Section D. In-piece negative controls (each command must fail; the    *)
(* compile stays rc 0 because Fail catches the failure). Battery         *)
(* controls: NC1 toy-root detector, NC2 narrow-bound trap x3, NC3        *)
(* transcription guard, NC4 sweep-point-3 trap x3, NC5 c0 nonzero x3     *)
(* (battery_kwin2_b.py, nc_fired=5).                                     *)
(* ============================== *)

(* per anchor: the constant term is c0_k, not zero (the zero claim must  *)
(* fail; s3 NC1 :597 form) *)
Fail Check (eq_refl : Z.eqb (M UA25 UB25 0) 0 = true).
Fail Check (eq_refl : Z.eqb (M UA26 UB26 0) 0 = true).
Fail Check (eq_refl : Z.eqb (M UA27 UB27 0) 0 = true).

(* per anchor: the bound is 3, not 2 (a too-narrow domain claim must     *)
(* fail; s3 NC2 :600 form) *)
Fail Check (eq_refl : (cnum UA25 UB25 / cden UA25) = 2%Z).
Fail Check (eq_refl : (cnum UA26 UB26 / cden UA26) = 2%Z).
Fail Check (eq_refl : (cnum UA27 UB27 / cden UA27) = 2%Z).

(* per anchor: 3 sits inside the sweep and is not a root (the zero claim *)
(* must fail; s3 NC3 :603 form) *)
Fail Check (eq_refl : Z.eqb (M UA25 UB25 3) 0 = true).
Fail Check (eq_refl : Z.eqb (M UA26 UB26 3) 0 = true).
Fail Check (eq_refl : Z.eqb (M UA27 UB27 3) 0 = true).

(* transcription guard: the mistyped A25 (a digit group dropped in this  *)
(* module's pilot-class hazard) must NOT equal the file literal (the     *)
(* equality below must fail; s3 battery NC3 in-piece re-cast)            *)
Fail Check (eq_refl : 39244360751755365252355521311977184648007394141308558501789532992598079067810408961329619526971300701048279398496876888064%Z = UA25).

(* ============================== *)
(* Section E. Four-proof face: assumptions printed for every load-       *)
(* bearing statement.                                                    *)
(* ============================== *)

Print Assumptions M_expand.
Print Assumptions M_split.
Print Assumptions root_divides.
Print Assumptions cauchy_mul.
Print Assumptions cauchy_bound.
Print Assumptions zseq_In.
Print Assumptions sweepb_gen_sound.
Print Assumptions linformR_eq.
Print Assumptions M_25_nz.
Print Assumptions root_div_25.
Print Assumptions linform_25_nz_nat.
Print Assumptions linform_25_nz_z.
Print Assumptions M_26_nz.
Print Assumptions root_div_26.
Print Assumptions linform_26_nz_nat.
Print Assumptions linform_26_nz_z.
Print Assumptions M_27_nz.
Print Assumptions root_div_27.
Print Assumptions linform_27_nz_nat.
Print Assumptions linform_27_nz_z.
