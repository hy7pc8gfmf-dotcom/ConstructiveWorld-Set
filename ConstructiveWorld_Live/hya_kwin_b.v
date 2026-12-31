(* ===================================================================== *)
(* hya_kwin_b.v - k-window anchors k = 12..16: the Cauchy [-3,3] seven-   *)
(* point scan engine of hya_sp_c.v copied verbatim and re-fed with five   *)
(* new frozen-table anchors, rows 12..16.                                 *)
(*                                                                        *)
(* Mission. The row-7 release precedent M_7_nz (hya_sp_c.v:533-546, cb_7  *)
(*   floor = 3, 7-point sweep zero-free) is the shape; the same per-row   *)
(*   quartic-channel road extends to frozen-table rows 12..16: each Cauchy *)
(*   bound reads 3 (nonzero remainder), each 7-point sweep is zero-free, so *)
(*   M_12_nz..M_16_nz are unconditional all-Z per-pin statements (forall  *)
(*   n : Z, M UAk UBk n <> 0). Honesty note: each M_k_nz is a per-pin     *)
(*   all-Z face only (the pin is frozen); the family-level universal stays *)
(*   reading-level and is not promoted; no normality, distribution, or rate *)
(*   claim; clear is not regular; the Bailey-Crandall main wall stands; the *)
(*   limb-2 body stays conjecture-layer. Release: five new per-pin all-Z  *)
(*   theorems; downgrade: rows 17..40 open (dispatcher window), the rt-2  *)
(*   global-shape machine negative stands untouched.                      *)
(* Dependencies. Rocq Stdlib only (ZArith, Lia, List); self-contained, no *)
(*   live Require.                                                        *)
(* Constructivity. Zero axiom, admit, Hypothesis carrier, Parameter,      *)
(*   Variable, Section, Coq.Reals, classical logic; no nia anywhere (every *)
(*   abs-product lift is a standalone minimal-context lemma); sixteen in-file *)
(*   Fail Check negative controls.                                        *)
(* Build. coqc (Rocq 9.3) -Q <module root> "" hya_kwin_b.v (Stdlib        *)
(*   closure; the assumption audit rides the in-file Print Assumptions).  *)
(* References. hya_sp_c.v :84-389 (the engine; itself from                *)
(*   hya_limb2_root.v); rows 12..16 from hya_limb2_nonzero.v, byte-parity *)
(*   with planb3_g1_calib.v :50-54 and :97-101.                           *)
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

(* ============================== *)
(* Section B. The five new anchors: frozen-table rows 12..16. The pin    *)
(* literals are the frozen-table bytes (double-source     *)
(* parity with ConstructiveWorld_Live/planb3_g1_calib.v re-checked       *)
(* mechanically by cross-check CHECK1). All five Cauchy bounds read 3 with   *)
(* nonzero remainder (cross-check CHECK2), so the SAME [-3,3] scan domain as *)
(* the row-7 precedent applies; each 7-point sweep is zero-free.         *)
(* [unconditional] Honest scope: per-pin all-Z faces only; rows 17..40   *)
(* stay open (dispatcher window); the limb-2 body stays conjecture-layer; *)
(* clear is not regular.                                                 *)
(* ============================== *)

(* the frozen calibration table, rows 1..16 excerpt (the earlier delivery      *)
(* :112-127 and :160-175 verbatim; default 0 outside, as in the canon)   *)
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
  | _ => 0%Z
  end.

(* the five anchor pins, rows 12..16 (hya_limb2_nonzero.v :123-127 and        *)
(* :171-175; = planb3_g1_calib.v :50-54 and :97-101)                     *)
Definition UA12 : Z := 1130050022478355843389594407333460371479208703173241822248960.
Definition UB12 : Z := (-359706094037075538479341958504245342201097233184198048155200)%Z.

Definition UA13 : Z := 788942622564733438898330472232680201581170162461319466868486963200.
Definition UB13 : Z := (-251128236394121622962055360758345650449968128068472562631791040000)%Z.

Definition UA14 : Z := 110069922310893678941469937990244572398332323518748057182206767713484800.
Definition UB14 : Z := (-35036344443039248439608946386559898932830127241407563578345605396984000)%Z.

Definition UA15 : Z := 1181965522985218301662536739288976383644751764153222479715687163558656737280.
Definition UB15 : Z := (-376231311094589454491257550691579082748840388718768054022960059926113688000)%Z.

Definition UA16 : Z := 282973214779696622016215950187841678662610060256252213156259139196540390987530240.
Definition UB16 : Z := (-90073171789586584040128154439634526292285251198587670851563782113431083126544000)%Z.

(* row bites: each pin IS frozen-table row k (sp :495-498 form) *)
Example cross_tA_12 : ftA 12%nat = UA12.
Proof. reflexivity. Qed.
Example cross_tB_12 : ftB 12%nat = UB12.
Proof. reflexivity. Qed.

Example cross_tA_13 : ftA 13%nat = UA13.
Proof. reflexivity. Qed.
Example cross_tB_13 : ftB 13%nat = UB13.
Proof. reflexivity. Qed.

Example cross_tA_14 : ftA 14%nat = UA14.
Proof. reflexivity. Qed.
Example cross_tB_14 : ftB 14%nat = UB14.
Proof. reflexivity. Qed.

Example cross_tA_15 : ftA 15%nat = UA15.
Proof. reflexivity. Qed.
Example cross_tB_15 : ftB 15%nat = UB15.
Proof. reflexivity. Qed.

Example cross_tA_16 : ftA 16%nat = UA16.
Proof. reflexivity. Qed.
Example cross_tB_16 : ftB 16%nat = UB16.
Proof. reflexivity. Qed.

(* pin nonzero (needed by the Cauchy bound; sp :501-503 form) *)
Example ua12_nz : UA12 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.

Example ua13_nz : UA13 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.

Example ua14_nz : UA14 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.

Example ua15_nz : UA15 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.

Example ua16_nz : UA16 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.

(* the constant-term faces c0_k = 120*UAk + 376*UBk (cross-check CHECK4     *)
(* parity; SP-3 downgrade carrier: no divisor list is cast, the sweep   *)
(* carries statement-level completeness)                                *)
Definition c0_12 : Z := 356511339462298738518752482418995909892484703530552563520000.

Example m0_12_lit : 120 * UA12 + 376 * UB12 = c0_12.
Proof. vm_compute. reflexivity. Qed.

Example M_12_0 : M UA12 UB12 0 = c0_12.
Proof. vm_compute. reflexivity. Qed.

Definition c0_13 : Z := 248897823578282434066841022783659620552403341612652474665004544000.

Example m0_13_lit : 120 * UA13 + 376 * UB13 = c0_13.
Proof. vm_compute. reflexivity. Qed.

Example M_13_0 : M UA13 UB13 0 = c0_13.
Proof. vm_compute. reflexivity. Qed.

Definition c0_14 : Z := 34725166724484059683428717482826689055750979480522956406864496352192000.

Example m0_14_lit : 120 * UA14 + 376 * UB14 = c0_14.
Proof. vm_compute. reflexivity. Qed.

Example M_14_0 : M UA14 UB14 0 = c0_14.
Proof. vm_compute. reflexivity. Qed.

Definition c0_15 : Z := 372889786660561310791569654643430923806225540129909253249477094820061785600.

Example m0_15_lit : 120 * UA15 + 376 * UB15 = c0_15.
Proof. vm_compute. reflexivity. Qed.

Example M_15_0 : M UA15 UB15 0 = c0_15.
Proof. vm_compute. reflexivity. Qed.

Definition c0_16 : Z := 89273180679039042857727953238419553613952780081301338563114628934759662923084800.

Example m0_16_lit : 120 * UA16 + 376 * UB16 = c0_16.
Proof. vm_compute. reflexivity. Qed.

Example M_16_0 : M UA16 UB16 0 = c0_16.
Proof. vm_compute. reflexivity. Qed.

(* the Cauchy bounds at rows 12..16 all evaluate to 3 (cross-check CHECK2   *)
(* parity: floor 3 with nonzero remainder per anchor; the SAME [-3,3]   *)
(* scan domain as the six sp pins and the row-7 precedent)              *)
Example cb_12 : cnum UA12 UB12 / cden UA12 = 3%Z.
Proof. vm_compute. reflexivity. Qed.

Example cb_13 : cnum UA13 UB13 / cden UA13 = 3%Z.
Proof. vm_compute. reflexivity. Qed.

Example cb_14 : cnum UA14 UB14 / cden UA14 = 3%Z.
Proof. vm_compute. reflexivity. Qed.

Example cb_15 : cnum UA15 UB15 / cden UA15 = 3%Z.
Proof. vm_compute. reflexivity. Qed.

Example cb_16 : cnum UA16 UB16 / cden UA16 = 3%Z.
Proof. vm_compute. reflexivity. Qed.

Example sweep_len : length (zseq (-3) 7) = 7%nat.
Proof. reflexivity. Qed.

(* the sweep blocks: 7 points each, zero-free (cross-check CHECK3 parity) *)
Example sweepb_12_true : sweepb_gen UA12 UB12 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.

Example sweepb_13_true : sweepb_gen UA13 UB13 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.

Example sweepb_14_true : sweepb_gen UA14 UB14 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.

Example sweepb_15_true : sweepb_gen UA15 UB15 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.

Example sweepb_16_true : sweepb_gen UA16 UB16 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.

(* ============================== *)
(* Section C. The five release theorems (sp Section D shape verbatim;    *)
(* the mechanical per-pin re-enumeration). [unconditional] Honest scope: *)
(* per-pin all-Z only; rows 17..40 open (dispatcher window); the rt-2    *)
(* global-shape negative STANDS for any global polynomial shape; the     *)
(* limb-2 body stays conjecture-layer (calib T5); clear is not regular.  *)
(* ============================== *)

Theorem M_12_nz : forall n : Z, M UA12 UB12 n <> 0.
(* [unconditional] the k-window release, row 12: any integer root       *)
(* satisfies the Cauchy bound 3, hence sits in the 7-point sweep, hence *)
(* is excluded by the cross check. Proof shape = sp M_7_nz :533-546.        *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA12 UB12 n ua12_nz Hz) as Hcb.
  rewrite cb_12 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA12 UB12 (-3) 7 n sweepb_12_true Hin Hz).
Qed.

Theorem M_13_nz : forall n : Z, M UA13 UB13 n <> 0.
(* [unconditional] the k-window release, row 13 (same shape). *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA13 UB13 n ua13_nz Hz) as Hcb.
  rewrite cb_13 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA13 UB13 (-3) 7 n sweepb_13_true Hin Hz).
Qed.

Theorem M_14_nz : forall n : Z, M UA14 UB14 n <> 0.
(* [unconditional] the k-window release, row 14 (same shape). *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA14 UB14 n ua14_nz Hz) as Hcb.
  rewrite cb_14 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA14 UB14 (-3) 7 n sweepb_14_true Hin Hz).
Qed.

Theorem M_15_nz : forall n : Z, M UA15 UB15 n <> 0.
(* [unconditional] the k-window release, row 15 (same shape). *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA15 UB15 n ua15_nz Hz) as Hcb.
  rewrite cb_15 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA15 UB15 (-3) 7 n sweepb_15_true Hin Hz).
Qed.

Theorem M_16_nz : forall n : Z, M UA16 UB16 n <> 0.
(* [unconditional] the k-window release, row 16 (same shape). *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA16 UB16 n ua16_nz Hz) as Hcb.
  rewrite cb_16 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA16 UB16 (-3) 7 n sweepb_16_true Hin Hz).
Qed.

(* the per-pin integer-root residual faces (SP-3 downgrade carrier;     *)
(* sp :549-551 form) *)
Lemma root_div_12 : forall r : Z, M UA12 UB12 r = 0 -> (r | c0_12).
(* [unconditional] root_divides instantiation; residual face only *)
Proof. intros r H. exact (root_divides UA12 UB12 r H). Qed.

Lemma root_div_13 : forall r : Z, M UA13 UB13 r = 0 -> (r | c0_13).
(* [unconditional] root_divides instantiation; residual face only *)
Proof. intros r H. exact (root_divides UA13 UB13 r H). Qed.

Lemma root_div_14 : forall r : Z, M UA14 UB14 r = 0 -> (r | c0_14).
(* [unconditional] root_divides instantiation; residual face only *)
Proof. intros r H. exact (root_divides UA14 UB14 r H). Qed.

Lemma root_div_15 : forall r : Z, M UA15 UB15 r = 0 -> (r | c0_15).
(* [unconditional] root_divides instantiation; residual face only *)
Proof. intros r H. exact (root_divides UA15 UB15 r H). Qed.

Lemma root_div_16 : forall r : Z, M UA16 UB16 r = 0 -> (r | c0_16).
(* [unconditional] root_divides instantiation; residual face only *)
Proof. intros r H. exact (root_divides UA16 UB16 r H). Qed.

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

Corollary linform_12_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA12 UB12 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA12 UB12 M_12_nz). Qed.

Corollary linform_12_nz_z : forall n : Z, n <> 0 -> linformR UA12 UB12 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA12 UB12 M_12_nz). Qed.

Corollary linform_13_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA13 UB13 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA13 UB13 M_13_nz). Qed.

Corollary linform_13_nz_z : forall n : Z, n <> 0 -> linformR UA13 UB13 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA13 UB13 M_13_nz). Qed.

Corollary linform_14_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA14 UB14 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA14 UB14 M_14_nz). Qed.

Corollary linform_14_nz_z : forall n : Z, n <> 0 -> linformR UA14 UB14 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA14 UB14 M_14_nz). Qed.

Corollary linform_15_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA15 UB15 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA15 UB15 M_15_nz). Qed.

Corollary linform_15_nz_z : forall n : Z, n <> 0 -> linformR UA15 UB15 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA15 UB15 M_15_nz). Qed.

Corollary linform_16_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA16 UB16 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA16 UB16 M_16_nz). Qed.

Corollary linform_16_nz_z : forall n : Z, n <> 0 -> linformR UA16 UB16 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA16 UB16 M_16_nz). Qed.

(* ============================== *)
(* Section D. In-piece negative controls (each command must fail; the    *)
(* compile stays rc 0 because Fail catches the failure). External cross-check         *)
(* controls: NC1 toy-root detector, NC2 narrow-bound trap x5, NC3        *)
(* transcription guard, NC4 sweep-point-3 trap x5, NC5 c0 nonzero x5     *)
(* (cross-check, nc_fired=5).                                      *)
(* ============================== *)

(* per anchor: the constant term is c0_k, not zero (the zero claim must  *)
(* fail; sp NC1 :597 form) *)
Fail Check (eq_refl : Z.eqb (M UA12 UB12 0) 0 = true).
Fail Check (eq_refl : Z.eqb (M UA13 UB13 0) 0 = true).
Fail Check (eq_refl : Z.eqb (M UA14 UB14 0) 0 = true).
Fail Check (eq_refl : Z.eqb (M UA15 UB15 0) 0 = true).
Fail Check (eq_refl : Z.eqb (M UA16 UB16 0) 0 = true).

(* per anchor: the bound is 3, not 2 (a too-narrow domain claim must     *)
(* fail; sp NC2 :600 form) *)
Fail Check (eq_refl : (cnum UA12 UB12 / cden UA12) = 2%Z).
Fail Check (eq_refl : (cnum UA13 UB13 / cden UA13) = 2%Z).
Fail Check (eq_refl : (cnum UA14 UB14 / cden UA14) = 2%Z).
Fail Check (eq_refl : (cnum UA15 UB15 / cden UA15) = 2%Z).
Fail Check (eq_refl : (cnum UA16 UB16 / cden UA16) = 2%Z).

(* per anchor: 3 sits inside the sweep and is not a root (the zero claim *)
(* must fail; sp NC3 :603 form) *)
Fail Check (eq_refl : Z.eqb (M UA12 UB12 3) 0 = true).
Fail Check (eq_refl : Z.eqb (M UA13 UB13 3) 0 = true).
Fail Check (eq_refl : Z.eqb (M UA14 UB14 3) 0 = true).
Fail Check (eq_refl : Z.eqb (M UA15 UB15 3) 0 = true).
Fail Check (eq_refl : Z.eqb (M UA16 UB16 3) 0 = true).

(* transcription guard: the mistyped A12 (a digit group dropped in this  *)
(* module's pilot-class hazard) must NOT equal the file literal (the       *)
(* equality below must fail; sp cross-check NC3 in-piece re-cast)            *)
Fail Check (eq_refl : 1130050022478355843389594403460371479208703173241822248960%Z = UA12).

(* ============================== *)
(* Section E. Assumption audit: assumptions printed for every load-       *)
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
Print Assumptions M_12_nz.
Print Assumptions root_div_12.
Print Assumptions linform_12_nz_nat.
Print Assumptions linform_12_nz_z.
Print Assumptions M_13_nz.
Print Assumptions root_div_13.
Print Assumptions linform_13_nz_nat.
Print Assumptions linform_13_nz_z.
Print Assumptions M_14_nz.
Print Assumptions root_div_14.
Print Assumptions linform_14_nz_nat.
Print Assumptions linform_14_nz_z.
Print Assumptions M_15_nz.
Print Assumptions root_div_15.
Print Assumptions linform_15_nz_nat.
Print Assumptions linform_15_nz_z.
Print Assumptions M_16_nz.
Print Assumptions root_div_16.
Print Assumptions linform_16_nz_nat.
Print Assumptions linform_16_nz_z.
