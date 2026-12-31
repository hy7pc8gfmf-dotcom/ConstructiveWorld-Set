(* ===================================================================== *)
(* hya_kwin3_b.v - k-window generation-3 anchors k = 35..37: the Cauchy   *)
(* [-3,3] seven-point scan engine copied verbatim through the generation-2 *)
(* byte carrier and re-fed with three new frozen-table anchors, rows      *)
(* 35..37.                                                                *)
(*                                                                        *)
(* Mission. The row-7 release precedent M_7_nz (hya_sp_c.v:533-546, cb_7  *)
(*   floor = 3, 7-point sweep zero-free) is the shape; the same per-row   *)
(*   quartic-channel road extends to frozen-table rows 35..37: each Cauchy *)
(*   bound reads 3 (nonzero remainder), each 7-point sweep is zero-free, so *)
(*   M_35_nz..M_37_nz are unconditional all-Z per-pin statements (forall  *)
(*   n : Z, M UAk UBk n <> 0). Honesty note: each M_k_nz is a per-pin     *)
(*   all-Z face only; the all-rows universal stays reading-level and is not *)
(*   promoted; no normality, distribution, or rate claim; clear is not    *)
(*   regular. Release: three new per-pin all-Z theorems; downgrade: the   *)
(*   all-rows universal open, the rt-2 global-shape machine negative stands *)
(*   untouched.                                                           *)
(* Dependencies. Rocq Stdlib only (ZArith, Lia, List); self-contained, no *)
(*   live Require.                                                        *)
(* Constructivity. Zero axiom, admit, Hypothesis carrier, Parameter,      *)
(*   Variable, Section, Coq.Reals, classical logic; no nia anywhere; ten  *)
(*   in-file Fail Check negative controls.                                *)
(* Build. coqc (Rocq 9.3) -Q <module root> "" hya_kwin3_b.v (Stdlib       *)
(*   closure; the assumption audit rides the in-file Print Assumptions).  *)
(* References. hya_sp_c.v :84-389 (the engine, via the generation-2 carrier *)
(*   hya_kwin2_b.v); rows 35..37 from hya_limb2_nonzero.v, byte-parity with *)
(*   planb3_g1_calib.v :73-75 and :120-122.                               *)
(* ===================================================================== *)

From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.

Open Scope Z_scope.

(* ============================== *)
(* Section A. The kernel quartic family and the Cauchy engine (verbatim *)
(* copies from hya_sp_c.v :84-389; line anchors given  *)
(* as sp :N).                                                            *)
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

(* SP-6 discipline: the deterministic monotonicity ladders (sp :147-186  *)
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

(* the campaign linform carrier face (sp :407-412 verbatim shape) *)
Definition linformR (a b n : Z) : Z :=
  a * n * (8 * D_odd n) + b * n * p_bbp n.

Lemma linformR_eq : forall a b n : Z, linformR a b n = n * M a b n.
(* [unconditional] sp :410-412 verbatim *)
Proof. intros a b n. unfold linformR, M. ring. Qed.

(* ==============================                                        *)
(* Section B. The three new anchors: frozen-table rows 35..37. The pin   *)
(* literals are the frozen-table bytes (double-source     *)
(* parity with ConstructiveWorld_Live/planb3_g1_calib.v re-checked       *)
(* mechanically by cross-check CHECK1). All three Cauchy bounds read 3 with  *)
(* nonzero remainder (cross-check CHECK2), so the SAME [-3,3] scan domain as *)
(* the row-7 precedent applies; each 7-point sweep is zero-free.         *)
(* [unconditional] Honest scope: per-pin all-Z faces only; the all-rows  *)
(* universal stays open; the limb-2 body stays conjecture-layer; clear   *)
(* is not regular.                                                       *)
(* ==============================                                        *)

(* the frozen calibration table, rows 1..37 excerpt (the earlier delivery      *)
(* :112-148 and :160-196 verbatim; default 0 outside, as in the canon)   *)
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
  | 28%nat => 758670983817743125181417198741709850696083208870412846864433915625165512364444318136363972739102757955209163857304688766382876080735969607680%Z
  | 29%nat => 17705604764571744021695858469470633671073716873226743689784831575156004729086948777361723173629388328276102603384805579999601528769502485532435808256%Z
  | 30%nat => 8865315651628414635736400457566733376549607523619886560237494114390483026530369412273232886086533389716474825867791840293923836375127576676880913268736%Z
  | 31%nat => 8591532171427925282196533428706762892766511756009713197014634575674036449236674414998242071403033700905885363906182178376756218246431489859664058962149376%Z
  | 32%nat => 26195995308106949482816677843770427333451688283634290258971193956093934229934646421506192895037006766368490866692578615609531482744822228721058536562539468454625280%Z
  | 33%nat => 1420082619729031959407497245743265351607414289126267755503010260384438349409012869780222176329181523393093004170834352250789618600493314200742354994965807941246831820800%Z
  | 34%nat => 57037255337609047056804830254977874865808615925691797385929445223401048110294934726129819280430309247318016866611297607712381903833854838501388901250763175102304107888640%Z
  | 35%nat => 3305573508740517276452133086396627233378794588225199769436328873037093009195556832086762456136289471758781250817631277441329378109170113233557224887108356420580266891595627888640%Z
  | 36%nat => 6645820668835663823884391270585772638187057876326371279811125488013455031904298885484009078906440481325841091860890999469871096359055286786588394071213367119509176968080395505500160%Z
  | 37%nat => 490577132065385454170592702571802067600503664348249579870797910706278286179209489814226883775680679005612453946359634655476425554979186070135933073745363123827668016198334542983987200%Z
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
  | 28%nat => (-241492474509970308545862407113528100101990379935507386078386828274826317755035988376492893011410538415975343188356908609095475217396939008000)%Z
  | 29%nat => (-5635869037426013668030127381245795628882413816842336107027071686243279409050105429490673676350031846539780724695106608992972870874545244535951321600)%Z
  | 30%nat => (-2821917616053218694069052596056833576065890412623759820321882546736176931445587257534093761622365794903793946302842021523459585648001994189924920201600)%Z
  | 31%nat => (-2734769627631598821117568807818745574357185564657008041060980283272165889750824589636108966220830374086762703455590488456095424042729815183628529994825600)%Z
  | 32%nat => (-8338444284994637534960319276024321652475312114213849289616907972201088157850354057363598152867944851317269892371232137139089683981030696201913103888011613510880000)%Z
  | 33%nat => (-452026337057527452208468016023084109998383805993371780053562331581631862246719564449135952360744915585527400362952927756574984525236467089108829809572662819871605120000)%Z
  | 34%nat => (-18155522254750142742390463072182798709188830341406333016772160013003887120858285187924515587682443938351863998959128852679804408829693941266911132985362116684235123968000)%Z
  | 35%nat => (-1052196727339347632837383092583243170022326476584760665590736440180268960702706030275171184660768972709981843632135823757889586832081121107780253394929760273830845122819432960000)%Z
  | 36%nat => (-2115430420694963748159846649712438068162238595320505826094419735768537776492024528757541863730061781061560056193934430426549647921568050498206041505122626209896108465291822472320000)%Z
  | 37%nat => (-156155551072103289006468847192186864911625400088011112422400195388525515452466353317889832069287198630700217494676425735989959053199834271019225497306052578431120351917596509272576000)%Z
  | _ => 0%Z
  end.

(* the three anchor pins, rows 35..37 (hya_limb2_nonzero.v :146-148 and       *)
(* :194-196; = planb3_g1_calib.v :73-75 and :120-122)                    *)
Definition UA35 : Z := 3305573508740517276452133086396627233378794588225199769436328873037093009195556832086762456136289471758781250817631277441329378109170113233557224887108356420580266891595627888640.
Definition UB35 : Z := (-1052196727339347632837383092583243170022326476584760665590736440180268960702706030275171184660768972709981843632135823757889586832081121107780253394929760273830845122819432960000)%Z.

Definition UA36 : Z := 6645820668835663823884391270585772638187057876326371279811125488013455031904298885484009078906440481325841091860890999469871096359055286786588394071213367119509176968080395505500160.
Definition UB36 : Z := (-2115430420694963748159846649712438068162238595320505826094419735768537776492024528757541863730061781061560056193934430426549647921568050498206041505122626209896108465291822472320000)%Z.

Definition UA37 : Z := 490577132065385454170592702571802067600503664348249579870797910706278286179209489814226883775680679005612453946359634655476425554979186070135933073745363123827668016198334542983987200.
Definition UB37 : Z := (-156155551072103289006468847192186864911625400088011112422400195388525515452466353317889832069287198630700217494676425735989959053199834271019225497306052578431120351917596509272576000)%Z.

(* row bites: each pin IS frozen-table row k (sp :495-498 form) *)
Example cross_tA_35 : ftA 35%nat = UA35.
Proof. reflexivity. Qed.

Example cross_tB_35 : ftB 35%nat = UB35.
Proof. reflexivity. Qed.

Example cross_tA_36 : ftA 36%nat = UA36.
Proof. reflexivity. Qed.

Example cross_tB_36 : ftB 36%nat = UB36.
Proof. reflexivity. Qed.

Example cross_tA_37 : ftA 37%nat = UA37.
Proof. reflexivity. Qed.

Example cross_tB_37 : ftB 37%nat = UB37.
Proof. reflexivity. Qed.

(* pin nonzero (needed by the Cauchy bound; sp :501-503 form) *)
Example ua35_nz : UA35 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.

Example ua36_nz : UA36 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.

Example ua37_nz : UA37 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.

(* the constant-term faces c0_k = 120*UAk + 376*UBk (cross-check CHECK4      *)
(* parity; SP-3 downgrade carrier: no divisor list is cast, the sweep    *)
(* carries statement-level completeness)                                 *)
Definition c0_35 : Z := 1042851569267363227399927556295836077060595391153962070242563256670031879249352466947129303905602872100576892432683559993040724237912051501491709959412907509234260811368553676800.

Example m0_35_lit : 120 * UA35 + 376 * UB35 = c0_35.
Proof. vm_compute. reflexivity. Qed.

Example M_35_0 : M UA35 UB35 0 = c0_35.
Proof. vm_compute. reflexivity. Qed.

Definition c0_36 : Z := 2096642078973289558024612178416002953445233318654362965833237912644399867514643445245348706269628079954349894387574096001863944577047427065135682619496599420164453219922211067699200.

Example m0_36_lit : 120 * UA36 + 376 * UB36 = c0_36.
Proof. vm_compute. reflexivity. Qed.

Example M_36_0 : M UA36 UB36 0 = c0_36.
Proof. vm_compute. reflexivity. Qed.

Definition c0_37 : Z := 154768644735417834038837764353986905289289288697771313673275818667800531377789930180649195029694795530212695564820081924946462594364642513083181862367805369218909622783857671589888000.

Example m0_37_lit : 120 * UA37 + 376 * UB37 = c0_37.
Proof. vm_compute. reflexivity. Qed.

Example M_37_0 : M UA37 UB37 0 = c0_37.
Proof. vm_compute. reflexivity. Qed.

(* the Cauchy bounds at rows 35..37 all evaluate to 3 (cross-check CHECK2    *)
(* parity: floor 3 with nonzero remainder per anchor; the SAME [-3,3]    *)
(* scan domain as the row-7 precedent)                                   *)
Example cb_35 : cnum UA35 UB35 / cden UA35 = 3%Z.
Proof. vm_compute. reflexivity. Qed.

Example cb_36 : cnum UA36 UB36 / cden UA36 = 3%Z.
Proof. vm_compute. reflexivity. Qed.

Example cb_37 : cnum UA37 UB37 / cden UA37 = 3%Z.
Proof. vm_compute. reflexivity. Qed.

Example sweep_len : length (zseq (-3) 7) = 7%nat.
Proof. reflexivity. Qed.

(* the sweep blocks: 7 points each, zero-free (cross-check CHECK3 parity) *)
Example sweepb_35_true : sweepb_gen UA35 UB35 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.

Example sweepb_36_true : sweepb_gen UA36 UB36 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.

Example sweepb_37_true : sweepb_gen UA37 UB37 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.

(* ==============================                                        *)
(* Section C. The three release theorems (sp Section D shape verbatim;   *)
(* the mechanical per-pin re-enumeration). [unconditional] Honest scope: *)
(* per-pin all-Z only; the all-rows universal is NOT claimed (per-pin    *)
(* accumulation is not the family universal); the rt-2 global-shape      *)
(* negative STANDS for any global polynomial shape; the limb-2 body      *)
(* stays conjecture-layer; clear is not regular.                         *)
(* ==============================                                        *)

Theorem M_35_nz : forall n : Z, M UA35 UB35 n <> 0.
(* [unconditional] the k-window release, row 35: any integer root        *)
(* satisfies the Cauchy bound 3, hence sits in the 7-point sweep, hence  *)
(* is excluded by the cross check. Proof shape = sp M_7_nz :533-546.         *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA35 UB35 n ua35_nz Hz) as Hcb.
  rewrite cb_35 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA35 UB35 (-3) 7 n sweepb_35_true Hin Hz).
Qed.

Theorem M_36_nz : forall n : Z, M UA36 UB36 n <> 0.
(* [unconditional] the k-window release, row 36: any integer root        *)
(* satisfies the Cauchy bound 3, hence sits in the 7-point sweep, hence  *)
(* is excluded by the cross check. Proof shape = sp M_7_nz :533-546.         *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA36 UB36 n ua36_nz Hz) as Hcb.
  rewrite cb_36 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA36 UB36 (-3) 7 n sweepb_36_true Hin Hz).
Qed.

Theorem M_37_nz : forall n : Z, M UA37 UB37 n <> 0.
(* [unconditional] the k-window release, row 37: any integer root        *)
(* satisfies the Cauchy bound 3, hence sits in the 7-point sweep, hence  *)
(* is excluded by the cross check. Proof shape = sp M_7_nz :533-546.         *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA37 UB37 n ua37_nz Hz) as Hcb.
  rewrite cb_37 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA37 UB37 (-3) 7 n sweepb_37_true Hin Hz).
Qed.

(* the per-pin integer-root residual faces (SP-3 downgrade carrier;     *)
(* sp :549-551 form) *)
Lemma root_div_35 : forall r : Z, M UA35 UB35 r = 0 -> (r | c0_35).
(* [unconditional] root_divides instantiation; residual face only *)
Proof. intros r H. exact (root_divides UA35 UB35 r H). Qed.

Lemma root_div_36 : forall r : Z, M UA36 UB36 r = 0 -> (r | c0_36).
(* [unconditional] root_divides instantiation; residual face only *)
Proof. intros r H. exact (root_divides UA36 UB36 r H). Qed.

Lemma root_div_37 : forall r : Z, M UA37 UB37 r = 0 -> (r | c0_37).
(* [unconditional] root_divides instantiation; residual face only *)
Proof. intros r H. exact (root_divides UA37 UB37 r H). Qed.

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

Corollary linform_35_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA35 UB35 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA35 UB35 M_35_nz). Qed.

Corollary linform_35_nz_z : forall n : Z, n <> 0 -> linformR UA35 UB35 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA35 UB35 M_35_nz). Qed.

Corollary linform_36_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA36 UB36 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA36 UB36 M_36_nz). Qed.

Corollary linform_36_nz_z : forall n : Z, n <> 0 -> linformR UA36 UB36 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA36 UB36 M_36_nz). Qed.

Corollary linform_37_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA37 UB37 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA37 UB37 M_37_nz). Qed.

Corollary linform_37_nz_z : forall n : Z, n <> 0 -> linformR UA37 UB37 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA37 UB37 M_37_nz). Qed.

(* ==============================                                        *)
(* Section D. In-piece negative controls (each command must fail; the    *)
(* compile stays rc 0 because Fail catches the failure). External cross-check         *)
(* controls: NC1 toy-root detector, NC2 narrow-bound trap x3, NC3        *)
(* transcription guard, NC4 sweep-point-3 trap x3, NC5 c0 nonzero x3     *)
(* (cross-check, nc_fired=5).                                     *)
(* ==============================                                        *)

(* per anchor: the constant term is c0_k, not zero (the zero claim must  *)
(* fail; sp NC1 :597 form) *)
Fail Check (eq_refl : Z.eqb (M UA35 UB35 0) 0 = true).
Fail Check (eq_refl : Z.eqb (M UA36 UB36 0) 0 = true).
Fail Check (eq_refl : Z.eqb (M UA37 UB37 0) 0 = true).

(* per anchor: the bound is 3, not 2 (a too-narrow domain claim must     *)
(* fail; sp NC2 :600 form) *)
Fail Check (eq_refl : (cnum UA35 UB35 / cden UA35) = 2%Z).
Fail Check (eq_refl : (cnum UA36 UB36 / cden UA36) = 2%Z).
Fail Check (eq_refl : (cnum UA37 UB37 / cden UA37) = 2%Z).

(* per anchor: 3 sits inside the sweep and is not a root (the zero claim *)
(* must fail; sp NC3 :603 form) *)
Fail Check (eq_refl : Z.eqb (M UA35 UB35 3) 0 = true).
Fail Check (eq_refl : Z.eqb (M UA36 UB36 3) 0 = true).
Fail Check (eq_refl : Z.eqb (M UA37 UB37 3) 0 = true).

(* transcription guard: the mistyped A35 (a digit group dropped in this  *)
(* module's pilot-class hazard) must NOT equal the file literal (the       *)
(* equality below must fail; sp cross-check NC3 in-piece re-cast)            *)
Fail Check (eq_refl : 3305573508740517276433086396627233378794588225199769436328873037093009195556832086762456136289471758781250817631277441329378109170113233557224887108356420580266891595627888640%Z = UA35).

(* ==============================                                        *)
(* Section E. Assumption audit: assumptions printed for every load-       *)
(* bearing statement.                                                    *)
(* ==============================                                        *)

Print Assumptions M_expand.
Print Assumptions M_split.
Print Assumptions root_divides.
Print Assumptions cauchy_mul.
Print Assumptions cauchy_bound.
Print Assumptions zseq_In.
Print Assumptions sweepb_gen_sound.
Print Assumptions linformR_eq.
Print Assumptions M_35_nz.
Print Assumptions root_div_35.
Print Assumptions linform_35_nz_nat.
Print Assumptions linform_35_nz_z.
Print Assumptions M_36_nz.
Print Assumptions root_div_36.
Print Assumptions linform_36_nz_nat.
Print Assumptions linform_36_nz_z.
Print Assumptions M_37_nz.
Print Assumptions root_div_37.
Print Assumptions linform_37_nz_nat.
Print Assumptions linform_37_nz_z.
