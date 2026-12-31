(* ===================================================================== *)
(* Mission. k-window module C of batch RED32-053, frozen-table rows       *)
(*   28..30. Three new anchors on the SAME Cauchy [-3,3] engine as        *)
(*   wave-red32-040/s3/hya_sp_c.v row 7 (carried verbatim through         *)
(*   wave-red32-050/s3/hya_kwin_c.v), plus the in-closure aggregation     *)
(*   face and, with the sibling modules hya_kwin2_a / hya_kwin2_b, the    *)
(*   full-window k = 21..30 aggregation. Each row pins the frozen-table   *)
(*   bytes (UAk, UBk) from wave-red32-010/hya_limb2_nonzero.v; the        *)
(*   Cauchy bound reads floor 3, the 7-point sweep is zero-free, and      *)
(*   M_k_nz is unconditional (the M_7_nz shape per row; dispatcher        *)
(*   window verdict 4.10-2 assigned rows 28..30). Two-form record: the    *)
(*   SELF-CONTAINED form was four-proofed GREEN first, both siblings      *)
(*   then landed in this batch, and the FINAL cross-module form re-ran    *)
(*   the FULL four-proof; it is the cast of record. E-a: clear is not     *)
(*   regular; supply faces only; no family-level promotion.               *)
(* Dependencies. Rocq Stdlib (ZArith, Lia, List) + sibling top modules     *)
(*   hya_kwin2_a, hya_kwin2_b (Require, qualified access, no Import; no   *)
(*   LIVE Require, no cross-batch Require).                               *)
(* Constructivity. Zero axioms, zero admits, zero Hypothesis/Parameter/   *)
(*   Variable/Section, zero Coq.Reals, zero classical logic; faces        *)
(*   [unconditional]; four in-file Fail Check faces + battery controls.   *)
(* Build. bash cpu_guard.sh -Direct -- coqc.exe -Q ConstructiveWorld_Live *)
(*   "" -Q [mint-tree]/wave-red32-053 "" -o                               *)
(*   [mint-tree]/wave-red32-053/hya_kwin2_c.vo hya_kwin2_c.v (Rocq 9.3.0; *)
(*   cwd = wave-red32-053/s3; .vo lands in wave-red32-053.)               *)
(* References. SHARED-BRIEF-PI-NORM-[batch].md :26/:37/:39; RED32-050     *)
(*   verdict + its s3/hya_kwin_c.v (verbatim engine); frozen rows         *)
(*   wave-red32-010; battery_kwin2_c.py (nc_fired = 4); cleaned           *)
(*   SETCI-RSI-W5CLEAN-001.                                               *)

From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.

(* same-batch sibling anchors for the full-window aggregation (no Import: *)
(* qualified access only, zero namespace collision with the verbatim     *)
(* engine below; the sibling M faces are conversion-identical since all  *)
(* three modules copied the same engine verbatim; the siblings were      *)
(* compiled as top modules at the batch root, so the batch root rides    *)
(* load path with the empty prefix, the same logical root as LIVE, the   *)
(* wave-red32-050 s3 JD-C3 form)                                         *)
Require hya_kwin2_a.
Require hya_kwin2_b.

Open Scope Z_scope.

(* ============================== *)
(* Section A. The kernel quartic family and the Cauchy engine (verbatim *)
(* copies from wave-red32-050/s3/hya_kwin_c.v:99-404, itself verbatim    *)
(* from wave-red32-040/s3/hya_sp_c.v:84-389; line anchors given).        *)
(* ============================== *)

Definition D1 (j : Z) : Z := 8 * j + 1.            (* sp_c :84 *)
Definition D4 (j : Z) : Z := 8 * j + 4.            (* sp_c :85 *)
Definition D5 (j : Z) : Z := 8 * j + 5.            (* sp_c :86 *)
Definition D6 (j : Z) : Z := 8 * j + 6.            (* sp_c :87 *)

(* the odd part of the BBP block denominator (sp_c :90) *)
Definition D_odd (j : Z) : Z := D1 j * (2 * j + 1) * D5 j * (4 * j + 3).

(* the block numerator with BBP weights (4, -2, -1, -1) (sp_c :93-95) *)
Definition p_bbp (j : Z) : Z :=
  4 * D4 j * D5 j * D6 j - 2 * D1 j * D5 j * D6 j
  - D1 j * D4 j * D6 j - D1 j * D4 j * D5 j.

(* the kernel quartic: A-channel plus B-channel (sp_c :98) *)
Definition M (a b n : Z) : Z := 8 * a * D_odd n + b * p_bbp n.

(* canonical family spots (sp_c :101-110) *)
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

(* [unconditional] the explicit quartic expansion (sp_c :113-119 verbatim) *)
Theorem M_expand : forall a b n : Z,
  M a b n = 4096 * a * (n * n * n * n)
          + 8192 * a * (n * n * n)
          + (5696 * a + 960 * b) * (n * n)
          + (1552 * a + 1208 * b) * n
          + (120 * a + 376 * b).
Proof. intros a b n. unfold M, D_odd, p_bbp, D1, D4, D5, D6. ring. Qed.

(* the W face: the quartic splits as M a b r = r * W a b r + c0 (sp_c :122) *)
Definition W (a b r : Z) : Z :=
  4096 * a * (r * r * r) + 8192 * a * (r * r)
  + (5696 * a + 960 * b) * r + (1552 * a + 1208 * b).

Lemma M_split : forall a b r : Z,
  M a b r = r * W a b r + (120 * a + 376 * b).
(* [unconditional] sp_c :129 verbatim *)
Proof. intros a b r. unfold M, W, D_odd, p_bbp, D1, D4, D5, D6. ring. Qed.

Theorem root_divides : forall a b r : Z,
  M a b r = 0 -> (r | (120 * a + 376 * b)).
(* [unconditional] sp_c :131-139 verbatim; the per-pin residual carrier *)
Proof.
  intros a b r H. rewrite M_split in H.
  exists (- W a b r)%Z.
  replace ((- W a b r) * r) with (-(W a b r * r)) by ring.
  lia.
Qed.

Lemma abs_ge1 : forall k : Z, k <> 0 -> 1 <= Z.abs k.
(* [unconditional] sp_c :141-145 verbatim *)
Proof.
  intros k Hk. destruct (Z.abs_spec k) as [[H1 H2] | [H1 H2]]; lia.
Qed.

(* SP-6 discipline: the deterministic monotonicity ladders (sp_c :149-186 *)
(* verbatim); nia is absent from this piece by construction.              *)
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

(* the Cauchy numerator/denominator (sp_c :189-193 verbatim) *)
Definition cnum (a b : Z) : Z :=
  8192 * Z.abs a + Z.abs (5696 * a + 960 * b)
  + Z.abs (1552 * a + 1208 * b) + Z.abs (120 * a + 376 * b).

Definition cden (a : Z) : Z := 4096 * Z.abs a.

Lemma cnum_nonneg : forall a b : Z, 0 <= cnum a b.
(* [unconditional] sp_c :195-197 verbatim *)
Proof. intros a b. unfold cnum. lia. Qed.

Lemma cden_pos : forall a : Z, a <> 0 -> 0 < cden a.
(* [unconditional] sp_c :199-210 verbatim *)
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
(* [unconditional] sp_c :212-324 verbatim (the triangle chain; the N     *)
(* equalities are applied by rewrite, never handed to lia).              *)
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
(* [unconditional] sp_c :326-345 verbatim *)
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
(* [unconditional] sp_c :347-358 verbatim (Z.div floor; the integer sweep *)
(* domain is [-floor, floor]).                                            *)
Proof.
  intros a b r Ha Hm.
  pose proof (cauchy_mul a b r Ha Hm) as H.
  apply Z.div_le_lower_bound.
  - apply cden_pos. exact Ha.
  - replace (cden a * Z.abs r) with (Z.abs r * cden a) by ring.
    exact H.
Qed.

(* the scan-domain machinery (sp_c :361-389 verbatim) *)
Fixpoint zseq (lo : Z) (cnt : nat) : list Z :=
  match cnt with
  | O => nil
  | S c' => lo :: zseq (lo + 1) c'
  end.

Lemma zseq_In : forall cnt : nat, forall lo c : Z,
  lo <= c -> c <= lo + Z.of_nat cnt - 1 -> In c (zseq lo cnt).
(* [unconditional] sp_c :367-376 verbatim *)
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
(* [unconditional] sp_c :381-389 verbatim *)
Proof.
  intros a b lo cnt c Hs Hin.
  pose proof (proj1 (forallb_forall _ _) Hs) as Hall.
  specialize (Hall c Hin). cbv beta in Hall.
  intro Hz. rewrite Hz in Hall. simpl in Hall. discriminate Hall.
Qed.

(* ============================== *)
(* Section C. The three new anchors k = 28..30 (this module's window).   *)
(* Pin literals are the wave-red32-010 frozen-table rows 28..30 bytes     *)
(* (tA :140-142, tB :188-190, verbatim from planb3_g1_calib); the battery *)
(* re-extracts them mechanically (NC3 guards the transcription trap).    *)
(* Each row: SAME [-3,3] Cauchy interface, bound floor 3, 7-point sweep   *)
(* zero-free, so M_k_nz is unconditional. Rows 21..27 stay in the sibling *)
(* modules' windows; the limb-2 body stays conjecture-layer.             *)
(* ============================== *)

(* frozen-table row 28 *)
Definition UA28 : Z := 758670983817743125181417198741709850696083208870412846864433915625165512364444318136363972739102757955209163857304688766382876080735969607680.
Definition UB28 : Z := (-241492474509970308545862407113528100101990379935507386078386828274826317755035988376492893011410538415975343188356908609095475217396939008000)%Z.

Example ua28_nz : UA28 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.

(* the constant-term face c0_28 = 120*UA28 + 376*UB28 *)
Definition c0_28 : Z := 239347642380339008525798774318616445181602208698764458258622443685166007839786546802348956401968510218370624054365014946046447947067285913600.

Example m0_28_lit : 120 * UA28 + 376 * UB28 = c0_28.
Proof. vm_compute. reflexivity. Qed.

Example M_28_0 : M UA28 UB28 0 = c0_28.
Proof. vm_compute. reflexivity. Qed.

(* the Cauchy bound at row 28 evaluates to 3 (battery parity with cb_7) *)
Example cb_28 : cnum UA28 UB28 / cden UA28 = 3%Z.
Proof. vm_compute. reflexivity. Qed.

(* the row-28 sweep battery: 7 points, zero-free *)
Example sweepb_28_true : sweepb_gen UA28 UB28 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem M_28_nz : forall n : Z, M UA28 UB28 n <> 0.
(* [unconditional] the row-28 release: any integer root satisfies the    *)
(* Cauchy bound 3, hence sits in the 7-point sweep, hence is excluded.   *)
(* Proof shape = M_7_nz (hya_sp_c :537-545; the 050 seats rows 8..20).   *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA28 UB28 n ua28_nz Hz) as Hcb.
  rewrite cb_28 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA28 UB28 (-3) 7 n sweepb_28_true Hin Hz).
Qed.

(* the per-row integer-root residual face (SP-3 downgrade carrier) *)
Lemma root_div_28 : forall r : Z, M UA28 UB28 r = 0 -> (r | c0_28).
(* [unconditional] root_divides instantiation; residual face only *)
Proof. intros r H. exact (root_divides UA28 UB28 r H). Qed.

(* frozen-table row 29 *)
Definition UA29 : Z := 17705604764571744021695858469470633671073716873226743689784831575156004729086948777361723173629388328276102603384805579999601528769502485532435808256.
Definition UB29 : Z := (-5635869037426013668030127381245795628882413816842336107027071686243279409050105429490673676350031846539780724695106608992972870874545244535951321600)%Z.

Example ua29_nz : UA29 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.

Definition c0_29 : Z := 5585813676428143424175120988056884069058429654490866532000834991247509687594211794913478527914625094174759920816584618594384003511286318374600069120.

Example m0_29_lit : 120 * UA29 + 376 * UB29 = c0_29.
Proof. vm_compute. reflexivity. Qed.

Example M_29_0 : M UA29 UB29 0 = c0_29.
Proof. vm_compute. reflexivity. Qed.

Example cb_29 : cnum UA29 UB29 / cden UA29 = 3%Z.
Proof. vm_compute. reflexivity. Qed.

Example sweepb_29_true : sweepb_gen UA29 UB29 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem M_29_nz : forall n : Z, M UA29 UB29 n <> 0.
(* [unconditional] the row-29 release; same shape. *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA29 UB29 n ua29_nz Hz) as Hcb.
  rewrite cb_29 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA29 UB29 (-3) 7 n sweepb_29_true Hin Hz).
Qed.

Lemma root_div_29 : forall r : Z, M UA29 UB29 r = 0 -> (r | c0_29).
(* [unconditional] root_divides instantiation; residual face only *)
Proof. intros r H. exact (root_divides UA29 UB29 r H). Qed.

(* frozen-table row 30 *)
Definition UA30 : Z := 8865315651628414635736400457566733376549607523619886560237494114390483026530369412273232886086533389716474825867791840293923836375127576676880913268736.
Definition UB30 : Z := (-2821917616053218694069052596056833576065890412623759820321882546736176931445587257534093761622365794903793946302842021523459585648001994189924920201600)%Z.

Example ua30_nz : UA30 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.

Definition c0_30 : Z := 2796854559399527318404278790638580585178107687852694787471456154055436960103520639968691960374467882150455294266420742450056161366559385813939596446720.

Example m0_30_lit : 120 * UA30 + 376 * UB30 = c0_30.
Proof. vm_compute. reflexivity. Qed.

Example M_30_0 : M UA30 UB30 0 = c0_30.
Proof. vm_compute. reflexivity. Qed.

Example cb_30 : cnum UA30 UB30 / cden UA30 = 3%Z.
Proof. vm_compute. reflexivity. Qed.

Example sweepb_30_true : sweepb_gen UA30 UB30 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem M_30_nz : forall n : Z, M UA30 UB30 n <> 0.
(* [unconditional] the row-30 release; same shape. *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA30 UB30 n ua30_nz Hz) as Hcb.
  rewrite cb_30 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA30 UB30 (-3) 7 n sweepb_30_true Hin Hz).
Qed.

Lemma root_div_30 : forall r : Z, M UA30 UB30 r = 0 -> (r | c0_30).
(* [unconditional] root_divides instantiation; residual face only *)
Proof. intros r H. exact (root_divides UA30 UB30 r H). Qed.

(* the on-closure excerpt of the frozen calibration table (hya_kwin_c.v  *)
(* :631-645 shape; this face carries the three anchor rows of THIS file, *)
(* default 0 outside; the full rows 1..40 table is wave-red32-010        *)
(* :108-201)                                                             *)
Definition kwA (k : Z) : Z :=
  if Z.eqb k 28 then UA28
  else if Z.eqb k 29 then UA29
  else if Z.eqb k 30 then UA30
  else 0%Z.

Definition kwB (k : Z) : Z :=
  if Z.eqb k 28 then UB28
  else if Z.eqb k 29 then UB29
  else if Z.eqb k 30 then UB30
  else 0%Z.

(* the table faces compute to the pinned literals at all three rows *)
Example cross_kw_28 : kwA 28 = UA28 /\ kwB 28 = UB28.
Proof. vm_compute. split. reflexivity. reflexivity. Qed.

Example cross_kw_29 : kwA 29 = UA29 /\ kwB 29 = UB29.
Proof. vm_compute. split. reflexivity. reflexivity. Qed.

Example cross_kw_30 : kwA 30 = UA30 /\ kwB 30 = UB30.
Proof. vm_compute. split. reflexivity. reflexivity. Qed.

(* ============================== *)
(* Section D. The in-closure aggregation face: the anchor rows of this   *)
(* file (28, 29, 30) are all zero-free over ALL of Z. The statement      *)
(* enumerates its anchor set explicitly (In k kwin2_rows), so the claim  *)
(* scope is machine-visible; rows 21..27 are NOT claimed here (they are  *)
(* the sibling modules' anchors) and rows 1..20 are NOT claimed here     *)
(* wave-red32-050 window, on shore in its own batch). This is an engine- *)
(* extension reading: per-row all-Z facts, zero family-level promotion   *)
(* (E-a).                                                                *)
(* ============================== *)

Definition kwin2_rows : list Z := 28 :: 29 :: 30 :: nil.

Theorem kwin2_c_agg : forall (k n : Z),
  In k kwin2_rows -> M (kwA k) (kwB k) n <> 0.
(* [unconditional] the three on-closure anchors, one branch per row; the *)
(* table faces compute to the pinned literals (Section C cross bites).   *)
Proof.
  intros k n Hk. unfold kwin2_rows in Hk.
  destruct Hk as [H|[H|[H|Hf]]].
  - subst k. exact (M_28_nz n).
  - subst k. exact (M_29_nz n).
  - subst k. exact (M_30_nz n).
  - contradiction.
Qed.

(* ============================== *)
(* Section D2. The FULL-WINDOW aggregation face k = 21..30: the two      *)
(* sibling k-window modules landed in this batch (hya_kwin2_a: rows      *)
(* 21..24, hya_kwin2_b: rows 25..27, both at the wave-red32-053 root as  *)
(* top modules; this module: rows 28..30), and the full k = 21..30       *)
(* window is aggregated here through a 10-row table face.                *)
(* SIBLING pins by qualified reference (zero literal duplication); the   *)
(* sibling M faces are conversion-identical to the engine below (all     *)
(* seats copy the same engine verbatim), so each branch discharges by    *)
(* conversion. The ADJACENCY ACCOUNT against the wave-red32-050          *)
(* aggregate (comments only, zero cross-wave Require, per the SP-6       *)
(* no-cross-wave discipline): (i) the two aggregates cover ADJACENT      *)
(* disjoint windows, rows 7..20 (14 anchors, the 050 face                *)
(* kwin_agg_7_20) and rows 21..30 (10 anchors, this face                *)
(* kwin2_agg_21_30), so 21 is the immediate successor of 20 with no gap  *)
(* and no overlap; (ii) both are finite conjunctions over explicitly     *)
(* In-enumerated anchor lists through the same M engine and the same     *)
(* [-3,3] interface with Cauchy floor 3 at every anchor (050 verdict     *)
(* 4.1 floor set {3} over rows 7..20; this batch rows 21..30 all floor   *)
(* 3, battery-verified); (iii) NEITHER is a forall-over-rows statement,  *)
(* and their conjunction is still not the universal statement: the       *)
(* per-pin accumulation gap (wave-red32-040 verdict 4.9-2) is unchanged  *)
(* by adjacency, and the limb-2 body forall p q stays conjecture-layer.  *)
(* Still per-row all-Z facts only.                                       *)
(* ============================== *)

Definition kwin2_all_rows : list Z :=
  21 :: 22 :: 23 :: 24 :: 25 :: 26 :: 27 :: 28 :: 29 :: 30 :: nil.

(* the full-window table face: rows 28..30 carry this file's pins; rows  *)
(* 21..27 carry the sibling pins by qualified reference                  *)
Definition kwin2_ftA (k : Z) : Z :=
  if Z.eqb k 21 then hya_kwin2_a.UA21
  else if Z.eqb k 22 then hya_kwin2_a.UA22
  else if Z.eqb k 23 then hya_kwin2_a.UA23
  else if Z.eqb k 24 then hya_kwin2_a.UA24
  else if Z.eqb k 25 then hya_kwin2_b.UA25
  else if Z.eqb k 26 then hya_kwin2_b.UA26
  else if Z.eqb k 27 then hya_kwin2_b.UA27
  else if Z.eqb k 28 then UA28
  else if Z.eqb k 29 then UA29
  else if Z.eqb k 30 then UA30
  else 0%Z.

Definition kwin2_ftB (k : Z) : Z :=
  if Z.eqb k 21 then hya_kwin2_a.UB21
  else if Z.eqb k 22 then hya_kwin2_a.UB22
  else if Z.eqb k 23 then hya_kwin2_a.UB23
  else if Z.eqb k 24 then hya_kwin2_a.UB24
  else if Z.eqb k 25 then hya_kwin2_b.UB25
  else if Z.eqb k 26 then hya_kwin2_b.UB26
  else if Z.eqb k 27 then hya_kwin2_b.UB27
  else if Z.eqb k 28 then UB28
  else if Z.eqb k 29 then UB29
  else if Z.eqb k 30 then UB30
  else 0%Z.

Theorem kwin2_agg_21_30 : forall (k n : Z),
  In k kwin2_all_rows -> M (kwin2_ftA k) (kwin2_ftB k) n <> 0.
(* [unconditional] the full k=21..30 window over the shared engine:      *)
(* three branches from this file's releases, seven from the sibling      *)
(* modules by conversion.                                                *)
Proof.
  intros k n Hk. unfold kwin2_all_rows in Hk.
  destruct Hk as [H1|[H2|[H3|[H4|[H5|[H6|[H7|[H8|[H9|[H10|Hf]]]]]]]]]].
  - subst k. exact (hya_kwin2_a.M_21_nz n).
  - subst k. exact (hya_kwin2_a.M_22_nz n).
  - subst k. exact (hya_kwin2_a.M_23_nz n).
  - subst k. exact (hya_kwin2_a.M_24_nz n).
  - subst k. exact (hya_kwin2_b.M_25_nz n).
  - subst k. exact (hya_kwin2_b.M_26_nz n).
  - subst k. exact (hya_kwin2_b.M_27_nz n).
  - subst k. exact (M_28_nz n).
  - subst k. exact (M_29_nz n).
  - subst k. exact (M_30_nz n).
  - contradiction.
Qed.

(* the sibling-bound residue: the window does NOT claim rows 1..20 (they *)
(* are the wave-red32-032 and wave-red32-050 records, adjacent but       *)
(* outside this closure) nor any row beyond 30 (rows 31..40 stay the     *)
(* dispatcher window, wave-red32-040 verdict 4.10-2 along).              *)

(* ============================== *)
(* Section E. The carrier-face generators and the per-row linformR       *)
(* consumption faces (hya_sp_c :554-586 shapes verbatim).                *)
(* ============================== *)

(* the pinned-row carrier face (hya_sp_c :407-408 linformR verbatim) *)
Definition linformR (a b n : Z) : Z :=
  a * n * (8 * D_odd n) + b * n * p_bbp n.

Lemma linformR_eq : forall a b n : Z, linformR a b n = n * M a b n.
(* [unconditional] hya_sp_c :410-412 verbatim *)
Proof. intros a b n. unfold linformR, M. ring. Qed.

Lemma linformR_nz_nat_gen : forall a b : Z,
  (forall n : Z, M a b n <> 0) ->
  forall n : nat, (1 <= n)%nat -> linformR a b (Z.of_nat n) <> 0.
(* [unconditional] hya_sp_c :554-566 verbatim *)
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
(* [unconditional] hya_sp_c :568-577 verbatim *)
Proof.
  intros a b Hm n Hn Hz. rewrite linformR_eq in Hz.
  destruct (proj1 (Z.mul_eq_0 _ _) Hz) as [Hc | Hc].
  - exact (Hn Hc).
  - exact (Hm n Hc).
Qed.

Corollary linform_28_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA28 UB28 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA28 UB28 M_28_nz). Qed.

Corollary linform_28_nz_z : forall n : Z, n <> 0 -> linformR UA28 UB28 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA28 UB28 M_28_nz). Qed.

Corollary linform_29_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA29 UB29 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA29 UB29 M_29_nz). Qed.

Corollary linform_29_nz_z : forall n : Z, n <> 0 -> linformR UA29 UB29 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA29 UB29 M_29_nz). Qed.

Corollary linform_30_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA30 UB30 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA30 UB30 M_30_nz). Qed.

Corollary linform_30_nz_z : forall n : Z, n <> 0 -> linformR UA30 UB30 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA30 UB30 M_30_nz). Qed.

(* ============================== *)
(* Section F. In-piece negative controls (each command must fail; the    *)
(* compile stays rc 0 because Fail catches the failure). Battery         *)
(* controls: NC1 toy-root detector, NC2 narrow-bound trap, NC3           *)
(* transcription guard, NC4 identity refuted (battery_kwin2_c.py,        *)
(* nc_fired = 4).                                                        *)
(* ============================== *)

(* NC1: the row-28 constant term is c0_28, not zero *)
Fail Check (eq_refl : Z.eqb (M UA28 UB28 0) 0 = true).

(* NC2: the row-30 Cauchy bound is 3, not 2 (a too-narrow domain claim)  *)
Fail Check (eq_refl : (cnum UA30 UB30 / cden UA30) = 2%Z).

(* NC3: 3 sits inside the row-29 sweep and is not a root *)
Fail Check (eq_refl : Z.eqb (M UA29 UB29 3) 0 = true).

(* NC4: scanner non-vacuity at this piece's domain: the toy family       *)
(* (318, -2457) HAS the root n = 1 (8*318 = 2544), so the claim that it  *)
(* has no root must fail                                                 *)
Fail Check (eq_refl : Z.eqb (M 318 (-2457) 1) 0 = false).

(* ============================== *)
(* Section G. Four-proof face: assumptions printed for every load-       *)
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
Print Assumptions M_28_nz.
Print Assumptions root_div_28.
Print Assumptions M_29_nz.
Print Assumptions root_div_29.
Print Assumptions M_30_nz.
Print Assumptions root_div_30.
Print Assumptions kwin2_c_agg.
Print Assumptions kwin2_agg_21_30.
Print Assumptions linform_28_nz_nat.
Print Assumptions linform_28_nz_z.
Print Assumptions linform_29_nz_nat.
Print Assumptions linform_29_nz_z.
Print Assumptions linform_30_nz_nat.
Print Assumptions linform_30_nz_z.
