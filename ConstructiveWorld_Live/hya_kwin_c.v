(* ===================================================================== *)
(* hya_kwin_c.v - k-window rows 17..20: three new anchors on the SAME     *)
(* Cauchy [-3,3] engine as hya_sp_c.v row 7, plus the on-closure          *)
(* aggregation face and the full-range aggregation hook.                  *)
(*                                                                        *)
(* Mission. The dispatcher window for rows 8..40 assigned this module the *)
(*   rows k = 17..20: each row carries the frozen-table pin (UAk, UBk); the *)
(*   same engine reads the Cauchy bound 3, the same 7-point sweep [-3,3] is *)
(*   zero-free, so M_k_nz : forall n : Z, M UAk UBk n <> 0 is unconditional *)
(*   (the M_7_nz proof shape, hya_sp_c.v:537-545, re-instantiated per row). *)
(*   The aggregation face kwin_c_agg enumerates this closure's anchors    *)
(*   {7, 17, 18, 19, 20} explicitly (row 7 re-cast verbatim; rows 8..16   *)
(*   belong to the sibling modules hya_kwin_a / hya_kwin_b, required here *)
(*   by qualified access). Honesty note: clear is not regular; no normality, *)
(*   distribution, or rate claim; supply faces only; per-row facts are never *)
(*   promoted to family-level claims.                                     *)
(* Dependencies. Rocq Stdlib (ZArith, Lia, List) + the same-delivery      *)
(*   siblings hya_kwin_a / hya_kwin_b (Require, qualified access only).   *)
(* Constructivity. Zero axiom, admit, Hypothesis carrier, Parameter,      *)
(*   Variable, Section, Coq.Reals, classical logic; no nia anywhere; four *)
(*   in-file Fail Check negative controls; the three-module closure is    *)
(*   kernel-checked (Axioms <none>).                                      *)
(* Build. coqc (Rocq 9.3) -Q <module root> "" hya_kwin_c.v after          *)
(*   hya_kwin_a and hya_kwin_b in dependency order.                       *)
(* References. hya_sp_c.v:84-389 (the engine, verbatim); rows 17..20 from *)
(*   hya_limb2_nonzero.v:128-131/:176-179 (= planb3_g1_calib.v rows).     *)
(* ===================================================================== *)

From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.

(* same-delivery sibling anchors for the full-range aggregation (no Import: *)
(* qualified access only, zero namespace collision with the verbatim    *)
(* engine below; the sibling M faces are conversion-identical since all *)
(* three modules copied the same engine verbatim; the siblings were       *)
(* compiled as top modules at the delivery root, so the delivery root rides the *)
(* load path with the empty prefix, the same logical root as LIVE)       *)
Require hya_kwin_a.
Require hya_kwin_b.

Open Scope Z_scope.

(* ============================== *)
(* Section A. The kernel quartic family and the Cauchy engine (verbatim *)
(* copies from hya_sp_c.v:84-389, itself verbatim from *)
(* hya_limb2_root.v; line anchors given).              *)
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
(* Section B. The row-7 base (verbatim re-cast of      *)
(* hya_sp_c.v:465-546 with line anchors; the rt-1 re-cast precedent).    *)
(* This anchor is NOT new content: it is the earlier R-4 release         *)
(* re-landed in this closure so the aggregation below can start at       *)
(* k = 7. The rt-2 global-shape negative STANDS untouched; the limb-2    *)
(* body stays conjecture-layer. [unconditional]                          *)
(* ============================== *)

(* frozen-table row 7 (hya_limb2_nonzero.v :118 tA 7 / :166 tB 7; hya_sp_c    *)
(* :465-466)                                                             *)
Definition UA7 : Z := 1347172462953838057496096076267520.
Definition UB7 : Z := (-428818313352773146987517929596000)%Z.

(* pin nonzero (needed by the Cauchy bound; hya_sp_c :501-502 shape) *)
Example ua7_nz : UA7 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.

(* the constant-term face c0_7 = 120*UA7 + 376*UB7 (hya_sp_c :507-510)  *)
Definition c0_7 : Z := 425009733817863632224787624006400.

Example m0_7_lit : 120 * UA7 + 376 * UB7 = c0_7.
Proof. vm_compute. reflexivity. Qed.

Example M_7_0 : M UA7 UB7 0 = c0_7.
Proof. vm_compute. reflexivity. Qed.

(* the Cauchy bound at row 7 evaluates to 3 (hya_sp_c :518-519) *)
Example cb_7 : cnum UA7 UB7 / cden UA7 = 3%Z.
Proof. vm_compute. reflexivity. Qed.

(* the row-7 sweep cross check: 7 points, zero-free (hya_sp_c :525-526) *)
Example sweepb_7_true : sweepb_gen UA7 UB7 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.

(* the row-7 release theorem (hya_sp_c :533-546 verbatim) *)
Theorem M_7_nz : forall n : Z, M UA7 UB7 n <> 0.
(* [unconditional] the the earlier R-4 release, re-landed in this    *)
(* closure; proof shape = M_1_nz..M_6_nz of the limb2-root module.           *)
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

(* the per-row integer-root residual face (SP-3 downgrade carrier;      *)
(* hya_sp_c :549-551 shape)                                              *)
Lemma root_div_7 : forall r : Z, M UA7 UB7 r = 0 -> (r | c0_7).
(* [unconditional] root_divides instantiation; residual face only *)
Proof. intros r H. exact (root_divides UA7 UB7 r H). Qed.

(* ============================== *)
(* Section C. The four new anchors k = 17..20 (this module's window).      *)
(* Pin literals are the frozen-table rows 17..20 bytes    *)
(* (:128-131 tA / :176-179 tB, verbatim from planb3_g1_calib); cross check   *)
(* CHECK1 re-extracts them mechanically (NC3 guards the transcription    *)
(* trap). Each row: SAME [-3,3] Cauchy interface, bound 3, 7-point sweep *)
(* zero-free, so M_k_nz is unconditional. Rows 8..16 stay in the other   *)
(* k-window modules' windows; the limb-2 body stays conjecture-layer.      *)
(* ============================== *)

(* frozen-table row 17 *)
Definition UA17 : Z := 9135196534172422325782160320248118607228037573693091257161666807246722302248151416832.
Definition UB17 : Z := (-2907823369058982760508610287834447800205543865791839060542143042454658410305905036800)%Z.

Example ua17_nz : UA17 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.

Definition c0_17 : Z := 2881997334513161142621770204021859990080015305439464095554232906655113994757876183040.

Example m0_17_lit : 120 * UA17 + 376 * UB17 = c0_17.
Proof. vm_compute. reflexivity. Qed.

Example M_17_0 : M UA17 UB17 0 = c0_17.
Proof. vm_compute. reflexivity. Qed.

Example cb_17 : cnum UA17 UB17 / cden UA17 = 3%Z.
Proof. vm_compute. reflexivity. Qed.

Example sweepb_17_true : sweepb_gen UA17 UB17 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem M_17_nz : forall n : Z, M UA17 UB17 n <> 0.
(* [unconditional] the row-17 release: any integer root satisfies the    *)
(* Cauchy bound 3, hence sits in the 7-point sweep, hence is excluded.   *)
(* Proof shape = M_7_nz (hya_sp_c :537-545).                             *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA17 UB17 n ua17_nz Hz) as Hcb.
  rewrite cb_17 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA17 UB17 (-3) 7 n sweepb_17_true Hin Hz).
Qed.

(* the per-row integer-root residual face (SP-3 downgrade carrier) *)
Lemma root_div_17 : forall r : Z, M UA17 UB17 r = 0 -> (r | c0_17).
(* [unconditional] root_divides instantiation; residual face only *)
Proof. intros r H. exact (root_divides UA17 UB17 r H). Qed.

(* frozen-table row 18 *)
Definition UA18 : Z := 1721813281759225046326104366864833669963917080777214485840375793910051546437923150170685440.
Definition UB18 : Z := (-548070189746518023261582301593527922531312614122856441062952478601604421453937755271296000)%Z.

Example ua18_nz : UA18 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.

Definition c0_18 : Z := 543202466416228812777578624613541523896506783071716461174963315002923105870182038474956800.

Example m0_18_lit : 120 * UA18 + 376 * UB18 = c0_18.
Proof. vm_compute. reflexivity. Qed.

Example M_18_0 : M UA18 UB18 0 = c0_18.
Proof. vm_compute. reflexivity. Qed.

Example cb_18 : cnum UA18 UB18 / cden UA18 = 3%Z.
Proof. vm_compute. reflexivity. Qed.

Example sweepb_18_true : sweepb_gen UA18 UB18 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem M_18_nz : forall n : Z, M UA18 UB18 n <> 0.
(* [unconditional] the row-18 release; same shape. *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA18 UB18 n ua18_nz Hz) as Hcb.
  rewrite cb_18 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA18 UB18 (-3) 7 n sweepb_18_true Hin Hz).
Qed.

Lemma root_div_18 : forall r : Z, M UA18 UB18 r = 0 -> (r | c0_18).
(* [unconditional] root_divides instantiation; residual face only *)
Proof. intros r H. exact (root_divides UA18 UB18 r H). Qed.

(* frozen-table row 19 *)
Definition UA19 : Z := 198704694658268551223364166453171896837668242425695960964203829860947575310886321039336032698368.
Definition UB19 : Z := (-63249668740858340766244433286737341213332934478106565182980960778739215992866516997486380339200)%Z.

Example ua19_nz : UA19 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.

Definition c0_19 : Z := 62687912429490018695793058567387324307005727315446806903618330507763823988548133665444916264960.

Example m0_19_lit : 120 * UA19 + 376 * UB19 = c0_19.
Proof. vm_compute. reflexivity. Qed.

Example M_19_0 : M UA19 UB19 0 = c0_19.
Proof. vm_compute. reflexivity. Qed.

Example cb_19 : cnum UA19 UB19 / cden UA19 = 3%Z.
Proof. vm_compute. reflexivity. Qed.

Example sweepb_19_true : sweepb_gen UA19 UB19 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem M_19_nz : forall n : Z, M UA19 UB19 n <> 0.
(* [unconditional] the row-19 release; same shape. *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA19 UB19 n ua19_nz Hz) as Hcb.
  rewrite cb_19 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA19 UB19 (-3) 7 n sweepb_19_true Hin Hz).
Qed.

Lemma root_div_19 : forall r : Z, M UA19 UB19 r = 0 -> (r | c0_19).
(* [unconditional] root_divides instantiation; residual face only *)
Proof. intros r H. exact (root_divides UA19 UB19 r H). Qed.

(* frozen-table row 20 *)
Definition UA20 : Z := 93232664665822790411471596328104499563210171013636577034977993606796446907707569624049009266486411264.
Definition UB20 : Z := (-29676878878389574560264477825441844590152912980892376452653443318779146931314816868512983024539865600)%Z.

Example ua20_nz : UA20 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.

Definition c0_20 : Z := 29413301624254814717147897006406381687725240820855697999664544954614382750537212324999494751379886080.

Example m0_20_lit : 120 * UA20 + 376 * UB20 = c0_20.
Proof. vm_compute. reflexivity. Qed.

Example M_20_0 : M UA20 UB20 0 = c0_20.
Proof. vm_compute. reflexivity. Qed.

Example cb_20 : cnum UA20 UB20 / cden UA20 = 3%Z.
Proof. vm_compute. reflexivity. Qed.

Example sweepb_20_true : sweepb_gen UA20 UB20 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem M_20_nz : forall n : Z, M UA20 UB20 n <> 0.
(* [unconditional] the row-20 release; same shape. *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA20 UB20 n ua20_nz Hz) as Hcb.
  rewrite cb_20 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA20 UB20 (-3) 7 n sweepb_20_true Hin Hz).
Qed.

Lemma root_div_20 : forall r : Z, M UA20 UB20 r = 0 -> (r | c0_20).
(* [unconditional] root_divides instantiation; residual face only *)
Proof. intros r H. exact (root_divides UA20 UB20 r H). Qed.

(* the on-closure excerpt of the frozen calibration table (hya_sp_c      *)
(* :470-492 shape; this face carries the five anchor rows of THIS file,  *)
(* default 0 outside, as in the canon; the full rows 1..40 table is      *)
(* hya_limb2_nonzero.v:108-201)                                               *)
Definition kwA (k : Z) : Z :=
  if Z.eqb k 7 then UA7
  else if Z.eqb k 17 then UA17
  else if Z.eqb k 18 then UA18
  else if Z.eqb k 19 then UA19
  else if Z.eqb k 20 then UA20
  else 0%Z.

Definition kwB (k : Z) : Z :=
  if Z.eqb k 7 then UB7
  else if Z.eqb k 17 then UB17
  else if Z.eqb k 18 then UB18
  else if Z.eqb k 19 then UB19
  else if Z.eqb k 20 then UB20
  else 0%Z.

(* the table faces compute to the pinned literals at all five rows *)
Example cross_kw_7 : kwA 7 = UA7 /\ kwB 7 = UB7.
Proof. vm_compute. split. reflexivity. reflexivity. Qed.

Example cross_kw_17 : kwA 17 = UA17 /\ kwB 17 = UB17.
Proof. vm_compute. split. reflexivity. reflexivity. Qed.

Example cross_kw_18 : kwA 18 = UA18 /\ kwB 18 = UB18.
Proof. vm_compute. split. reflexivity. reflexivity. Qed.

Example cross_kw_19 : kwA 19 = UA19 /\ kwB 19 = UB19.
Proof. vm_compute. split. reflexivity. reflexivity. Qed.

Example cross_kw_20 : kwA 20 = UA20 /\ kwB 20 = UB20.
Proof. vm_compute. split. reflexivity. reflexivity. Qed.

(* ============================== *)
(* Section D. The aggregation face: the anchor rows of this closure      *)
(* (7, 17, 18, 19, 20) are all-zero-free over ALL of Z. The statement    *)
(* enumerates its anchor set explicitly (In k kwin_rows), so the claim   *)
(* scope is machine-visible; rows 8..16 are NOT claimed here (they are   *)
(* the other k-window modules' anchors, not landed at cast time). The   *)
(* full-range k=7..20 cross-file aggregation rides the adjudication     *)
(* window. This is an engine-extension reading: per-row all-Z facts,    *)
(* zero family-level promotion (honesty note).                                    *)
(* ============================== *)

Definition kwin_rows : list Z := 7 :: 17 :: 18 :: 19 :: 20 :: nil.

Theorem kwin_c_agg : forall (k n : Z),
  In k kwin_rows -> M (kwA k) (kwB k) n <> 0.
(* [unconditional] the five on-closure anchors, one branch per row; the  *)
(* table faces compute to the pinned literals (Section C cross bites).   *)
Proof.
  intros k n Hk. unfold kwin_rows in Hk.
  destruct Hk as [H|[H|[H|[H|[H|Hf]]]]].
  - subst k. exact (M_7_nz n).
  - subst k. exact (M_17_nz n).
  - subst k. exact (M_18_nz n).
  - subst k. exact (M_19_nz n).
  - subst k. exact (M_20_nz n).
  - contradiction.
Qed.

(* ============================== *)
(* Section D2. The FULL-RANGE aggregation face k = 7..20: once the two   *)
(* sibling k-window modules land (hya_kwin_a: rows 7..11, hya_kwin_b: rows *)
(* 12..16, both in this delivery at delivery root; this module: rows     *)
(* 17..20), the full k=7..20 window is aggregated here through a 14-row  *)
(* table face. Rows 8..16 carry the SIBLING pins by qualified reference  *)
(* (zero literal duplication); the sibling M faces are conversion-       *)
(* identical to the engine below (same verbatim copy), so each branch    *)
(* discharges by conversion. Still per-row all-Z facts only: 14 pinned   *)
(* rows do NOT make a family-level universal over all (A,B) or all rows  *)
(* 1..40 (honesty note; per-pin accumulation is not the universal statement, the  *)
(* the earlier verdict 4.9-2 shape). The statement enumerates its     *)
(* anchor list explicitly.                                               *)
(* ============================== *)

Definition kwin_all_rows : list Z :=
  7 :: 8 :: 9 :: 10 :: 11 :: 12 :: 13 :: 14 :: 15 :: 16
  :: 17 :: 18 :: 19 :: 20 :: nil.

(* the full-window table face: rows 7 and 17..20 carry this file's pins; *)
(* rows 8..16 carry the sibling pins by qualified reference              *)
Definition kwin_ftA (k : Z) : Z :=
  if Z.eqb k 7 then UA7
  else if Z.eqb k 8 then hya_kwin_a.UA8
  else if Z.eqb k 9 then hya_kwin_a.UA9
  else if Z.eqb k 10 then hya_kwin_a.UA10
  else if Z.eqb k 11 then hya_kwin_a.UA11
  else if Z.eqb k 12 then hya_kwin_b.UA12
  else if Z.eqb k 13 then hya_kwin_b.UA13
  else if Z.eqb k 14 then hya_kwin_b.UA14
  else if Z.eqb k 15 then hya_kwin_b.UA15
  else if Z.eqb k 16 then hya_kwin_b.UA16
  else if Z.eqb k 17 then UA17
  else if Z.eqb k 18 then UA18
  else if Z.eqb k 19 then UA19
  else if Z.eqb k 20 then UA20
  else 0%Z.

Definition kwin_ftB (k : Z) : Z :=
  if Z.eqb k 7 then UB7
  else if Z.eqb k 8 then hya_kwin_a.UB8
  else if Z.eqb k 9 then hya_kwin_a.UB9
  else if Z.eqb k 10 then hya_kwin_a.UB10
  else if Z.eqb k 11 then hya_kwin_a.UB11
  else if Z.eqb k 12 then hya_kwin_b.UB12
  else if Z.eqb k 13 then hya_kwin_b.UB13
  else if Z.eqb k 14 then hya_kwin_b.UB14
  else if Z.eqb k 15 then hya_kwin_b.UB15
  else if Z.eqb k 16 then hya_kwin_b.UB16
  else if Z.eqb k 17 then UB17
  else if Z.eqb k 18 then UB18
  else if Z.eqb k 19 then UB19
  else if Z.eqb k 20 then UB20
  else 0%Z.

Theorem kwin_agg_7_20 : forall (k n : Z),
  In k kwin_all_rows -> M (kwin_ftA k) (kwin_ftB k) n <> 0.
(* [unconditional] the full k=7..20 window over the campaign engine:     *)
(* five branches from this file's releases, nine from the sibling       *)
(* modules by conversion.                                                *)
Proof.
  intros k n Hk. unfold kwin_all_rows in Hk.
  destruct Hk as [H1|[H2|[H3|[H4|[H5|[H6|[H7|[H8|[H9|[H10|[H11|[H12|[H13|[H14|Hf]]]]]]]]]]]]]].
  - subst k. exact (M_7_nz n).
  - subst k. exact (hya_kwin_a.M_8_nz n).
  - subst k. exact (hya_kwin_a.M_9_nz n).
  - subst k. exact (hya_kwin_a.M_10_nz n).
  - subst k. exact (hya_kwin_a.M_11_nz n).
  - subst k. exact (hya_kwin_b.M_12_nz n).
  - subst k. exact (hya_kwin_b.M_13_nz n).
  - subst k. exact (hya_kwin_b.M_14_nz n).
  - subst k. exact (hya_kwin_b.M_15_nz n).
  - subst k. exact (hya_kwin_b.M_16_nz n).
  - subst k. exact (M_17_nz n).
  - subst k. exact (M_18_nz n).
  - subst k. exact (M_19_nz n).
  - subst k. exact (M_20_nz n).
  - contradiction.
Qed.

(* the sibling-bound residue: the window does NOT claim rows 1..6 (they *)
(* are the limb2-root pins) nor any row beyond 20 (rows 21..40    *)
(* stay the dispatcher window); rows 1..6 read-level records live at    *)
(* hya_limb2_root.v:682-749, outside this closure.    *)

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

Corollary linform_7_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA7 UB7 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA7 UB7 M_7_nz). Qed.

Corollary linform_7_nz_z : forall n : Z, n <> 0 -> linformR UA7 UB7 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA7 UB7 M_7_nz). Qed.

Corollary linform_17_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA17 UB17 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA17 UB17 M_17_nz). Qed.

Corollary linform_17_nz_z : forall n : Z, n <> 0 -> linformR UA17 UB17 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA17 UB17 M_17_nz). Qed.

Corollary linform_18_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA18 UB18 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA18 UB18 M_18_nz). Qed.

Corollary linform_18_nz_z : forall n : Z, n <> 0 -> linformR UA18 UB18 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA18 UB18 M_18_nz). Qed.

Corollary linform_19_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA19 UB19 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA19 UB19 M_19_nz). Qed.

Corollary linform_19_nz_z : forall n : Z, n <> 0 -> linformR UA19 UB19 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA19 UB19 M_19_nz). Qed.

Corollary linform_20_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA20 UB20 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA20 UB20 M_20_nz). Qed.

Corollary linform_20_nz_z : forall n : Z, n <> 0 -> linformR UA20 UB20 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA20 UB20 M_20_nz). Qed.

(* ============================== *)
(* Section F. In-piece negative controls (each command must fail; the    *)
(* compile stays rc 0 because Fail catches the failure). External cross-check         *)
(* controls: NC1 toy-root detector, NC2 narrow-bound trap, NC3           *)
(* transcription guard, NC4 identity refuted (cross-check,        *)
(* nc_fired=4).                                                          *)
(* ============================== *)

(* NC1: the row-17 constant term is c0_17, not zero *)
Fail Check (eq_refl : Z.eqb (M UA17 UB17 0) 0 = true).

(* NC2: the row-20 Cauchy bound is 3, not 2 (a too-narrow domain claim)  *)
Fail Check (eq_refl : (cnum UA20 UB20 / cden UA20) = 2%Z).

(* NC3: 3 sits inside the row-19 sweep and is not a root *)
Fail Check (eq_refl : Z.eqb (M UA19 UB19 3) 0 = true).

(* NC4: scanner non-vacuity at this piece's domain: the toy family       *)
(* (318, -2457) HAS the root n = 1 (8*318 = 2544), so the claim that it  *)
(* has no root must fail                                                 *)
Fail Check (eq_refl : Z.eqb (M 318 (-2457) 1) 0 = false).

(* ============================== *)
(* Section G. Assumption audit: assumptions printed for every load-       *)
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
Print Assumptions M_7_nz.
Print Assumptions root_div_7.
Print Assumptions M_17_nz.
Print Assumptions root_div_17.
Print Assumptions M_18_nz.
Print Assumptions root_div_18.
Print Assumptions M_19_nz.
Print Assumptions root_div_19.
Print Assumptions M_20_nz.
Print Assumptions root_div_20.
Print Assumptions kwin_c_agg.
Print Assumptions kwin_agg_7_20.
Print Assumptions linform_7_nz_nat.
Print Assumptions linform_7_nz_z.
Print Assumptions linform_17_nz_nat.
Print Assumptions linform_17_nz_z.
Print Assumptions linform_18_nz_nat.
Print Assumptions linform_18_nz_z.
Print Assumptions linform_19_nz_nat.
Print Assumptions linform_19_nz_z.
Print Assumptions linform_20_nz_nat.
Print Assumptions linform_20_nz_z.
