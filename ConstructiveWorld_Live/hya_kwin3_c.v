(* ===================================================================== *)
(* hya_kwin3_c.v - k-window generation-3 rows 38..40 (the last three      *)
(* explicit frozen-table arms): three new anchors on the SAME Cauchy      *)
(* [-3,3] engine, plus the three aggregation faces (in-closure, window,   *)
(* full-window adjacency).                                                *)
(*                                                                        *)
(* Mission. The dispatcher window for rows 31..40 assigned this module the *)
(*   rows k = 38..40: each row carries the frozen-table pin (UAk, UBk) from *)
(*   hya_limb2_nonzero.v (the final arms before the default arm 0); the same *)
(*   engine reads the Cauchy bound floor 3, the 7-point sweep [-3,3] is   *)
(*   zero-free, so M_k_nz : forall n : Z, M UAk UBk n <> 0 is unconditional *)
(*   (the M_7_nz proof shape, hya_sp_c.v:537-545, re-instantiated per row). *)
(*   The in-closure aggregate kwin3_c_agg enumerates {38, 39, 40} explicitly; *)
(*   the k = 31..40 window aggregate and the FULL-WINDOW k = 7..40 adjacency *)
(*   aggregate comparison ride the sibling modules plus cross-delivery    *)
(*   Requires of the k = 7..20 and k = 21..30 modules. Honesty note: clear *)
(*   is not regular; no normality, distribution, or rate claim; aggregates *)
(*   are finite conjunctions over enumerated anchor lists, not forall-over- *)
(*   rows statements.                                                     *)
(* Dependencies. Rocq Stdlib (ZArith, Lia, List) + the k-window modules of *)
(*   the full-window face (two same-delivery siblings, three k = 7..20    *)
(*   modules, three k = 21..30 modules; qualified access, zero duplication). *)
(* Constructivity. Zero axiom, admit, Hypothesis carrier, Parameter,      *)
(*   Variable, Section, Coq.Reals, classical logic; no nia anywhere; the  *)
(*   multi-module closure is kernel-checked (Axioms <none>).              *)
(* Build. coqc (Rocq 9.3) -Q <module root> "" hya_kwin3_c.v after the     *)
(*   eight required k-window modules in dependency order.                 *)
(* References. hya_sp_c.v:84-389 (the engine, verbatim via the generation *)
(*   chain); rows 38..40 from hya_limb2_nonzero.v:108-153/:156-201.       *)
(* ===================================================================== *)

From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.

(* the eight k-window modules of the full-window face (FINAL form only): *)
(* two same-delivery siblings (hya_kwin3_a rows 31..34, hya_kwin3_b rows     *)
(* 35..37, this delivery at the delivery root) plus three k = 7..20    *)
(* modules (hya_kwin_a rows 7..11, hya_kwin_b rows 12..16,               *)
(* hya_kwin_c rows 17..20 plus its own row-7 carry) and three            *)
(* k = 21..30 modules (hya_kwin2_a rows 21..24, hya_kwin2_b rows         *)
(* 25..27, hya_kwin2_c rows 28..30) at their wave roots. Qualified       *)
(* access only (no Import: zero namespace collision with the verbatim    *)
(* engine below); the eight M faces are conversion-identical to the      *)
(* engine since all nine modules copied it verbatim; no LIVE tree Require  *)
(* anywhere. The cross-delivery Requires ride the dispatch ruling (the 040-     *)
(* window full-domain closure ruling).                                   *)
Require hya_kwin3_a.
Require hya_kwin3_b.
Require hya_kwin_a.
Require hya_kwin_b.
Require hya_kwin_c.
Require hya_kwin2_a.
Require hya_kwin2_b.
Require hya_kwin2_c.

Open Scope Z_scope.

(* ============================== *)
(* Section A. The kernel quartic family and the Cauchy engine (verbatim *)
(* copies from hya_kwin2_c.v:95-423, itself verbatim   *)
(* from hya_kwin_c.v:99-404, from    *)
(* hya_sp_c.v:84-389; line anchors given).                               *)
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
(* Section C. The three new anchors k = 38..40 (this module's window, the  *)
(* LAST three explicit arms of the frozen table: rows 1..40 at           *)
(* hya_limb2_nonzero.v :108-153 (tA) and :156-201 (tB),   *)
(* closing with the default arm `_ => 0%Z` beyond 40). Pin literals are  *)
(* the frozen-table row bytes (verbatim from planb3_g1_calib); the probe *)
(* and the external cross checks re-extract them mechanically (NC3 guards the          *)
(* transcription trap). Each row: SAME [-3,3] Cauchy interface, bound    *)
(* floor 3, nonzero remainder, 7-point sweep zero-free, so M_k_nz is     *)
(* unconditional. Rows 31..37 stay in the sibling modules' windows; the    *)
(* limb-2 body stays conjecture-layer.                                   *)
(* ============================== *)

(* frozen-table row 38 *)
Definition UA38 : Z := 29749551099471504844052923064016943761511487113454279488393134980085710771552961255264883676794504290454963160124480483516172614363801802640807376411864115045417583709199152123809600897024000.
Definition UB38 : Z := (-9469576224491639341677931855679882324987909261251650095503606847342559832284029001372998724035201155925879783145583608518591067094005350722958145018540737125785899816051815818946490217600000)%Z.

Example ua38_nz : UA38 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.

(* the constant-term face c0_38 = 120*UA38 + 376*UB38 *)
Definition c0_38 : Z := 9385471527724188815448389946397497185924571383893102697820023009482795647560446115538520978104880226464780752198221218950472496310204445064622642452376646154611714268415506933271785825280000.

Example m0_38_lit : 120 * UA38 + 376 * UB38 = c0_38.
Proof. vm_compute. reflexivity. Qed.

Example M_38_0 : M UA38 UB38 0 = c0_38.
Proof. vm_compute. reflexivity. Qed.

(* the Cauchy bound at row 38 evaluates to 3 (cross-check parity with cb_7) *)
Example cb_38 : cnum UA38 UB38 / cden UA38 = 3%Z.
Proof. vm_compute. reflexivity. Qed.

(* the row-38 sweep cross check: 7 points, zero-free *)
Example sweepb_38_true : sweepb_gen UA38 UB38 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem M_38_nz : forall n : Z, M UA38 UB38 n <> 0.
(* [unconditional] the row-38 release: any integer root satisfies the    *)
(* Cauchy bound 3, hence sits in the 7-point sweep, hence is excluded.   *)
(* Proof shape = M_7_nz (hya_sp_c :537-545; the k = 7..20 modules rows 7..20,    *)
(* the the k = 21..30 modules rows 21..30).                                           *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA38 UB38 n ua38_nz Hz) as Hcb.
  rewrite cb_38 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA38 UB38 (-3) 7 n sweepb_38_true Hin Hz).
Qed.

(* the per-row integer-root residual face (SP-3 downgrade carrier) *)
Lemma root_div_38 : forall r : Z, M UA38 UB38 r = 0 -> (r | c0_38).
(* [unconditional] root_divides instantiation; residual face only *)
Proof. intros r H. exact (root_divides UA38 UB38 r H). Qed.

(* frozen-table row 39 *)
Definition UA39 : Z := 335432855922123796012218551346637554317219227289409815435909843518827298762527244893556094390078996476044802550284457501029826299490227248386051519176622198427770804020811369729643962168875417600.
Definition UB39 : Z := (-106771594190875080232294895218648193254352295788837427611117525713580329809490438372185966080396987138980221885600369770099668192826934726746771647333627907950351396317870025504139547214289280000)%Z.

Example ua39_nz : UA39 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.

Definition c0_39 : Z := 105823294885825354123345559384785854429844058126305070528991553953071843134864559284808080580212412868812877048395866566103915435899812549540042903750570422000371466978234778000805707692280832000.

Example m0_39_lit : 120 * UA39 + 376 * UB39 = c0_39.
Proof. vm_compute. reflexivity. Qed.

Example M_39_0 : M UA39 UB39 0 = c0_39.
Proof. vm_compute. reflexivity. Qed.

Example cb_39 : cnum UA39 UB39 / cden UA39 = 3%Z.
Proof. vm_compute. reflexivity. Qed.

Example sweepb_39_true : sweepb_gen UA39 UB39 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem M_39_nz : forall n : Z, M UA39 UB39 n <> 0.
(* [unconditional] the row-39 release; same shape. *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA39 UB39 n ua39_nz Hz) as Hcb.
  rewrite cb_39 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA39 UB39 (-3) 7 n sweepb_39_true Hin Hz).
Qed.

Lemma root_div_39 : forall r : Z, M UA39 UB39 r = 0 -> (r | c0_39).
(* [unconditional] root_divides instantiation; residual face only *)
Proof. intros r H. exact (root_divides UA39 UB39 r H). Qed.

(* frozen-table row 40 *)
Definition UA40 : Z := 106079813722576417341237424978647640493071435024145265123689921159426515217743865781411869954467349560052764956829642854903598595368542817954204678293195547312862406679785600549965294713206185813606400.
Definition UB40 : Z := (-33766253432431015230851314498972223753396854406979180209133877784045646073810744880418586111369333637698133997870584327017844643480427770344203353276345672903720878100267140705225319046372246504320000)%Z.

Example ua40_nz : UA40 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.

Definition c0_40 : Z := 33466356115108354148396745824160727891354945873260056208452492330018902376423818732036016661212499431833411620217435629722245495584296505084100563277492665744438635873827160831115404148777612008448000.

Example m0_40_lit : 120 * UA40 + 376 * UB40 = c0_40.
Proof. vm_compute. reflexivity. Qed.

Example M_40_0 : M UA40 UB40 0 = c0_40.
Proof. vm_compute. reflexivity. Qed.

Example cb_40 : cnum UA40 UB40 / cden UA40 = 3%Z.
Proof. vm_compute. reflexivity. Qed.

Example sweepb_40_true : sweepb_gen UA40 UB40 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem M_40_nz : forall n : Z, M UA40 UB40 n <> 0.
(* [unconditional] the row-40 release; same shape. *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA40 UB40 n ua40_nz Hz) as Hcb.
  rewrite cb_40 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA40 UB40 (-3) 7 n sweepb_40_true Hin Hz).
Qed.

Lemma root_div_40 : forall r : Z, M UA40 UB40 r = 0 -> (r | c0_40).
(* [unconditional] root_divides instantiation; residual face only *)
Proof. intros r H. exact (root_divides UA40 UB40 r H). Qed.

(* the on-closure excerpt of the frozen calibration table (hya_kwin_c.v  *)
(* :631-645 and hya_kwin2_c.v :559-569 shapes; this face carries the     *)
(* three anchor rows of THIS file, default 0 outside; the full rows      *)
(* 1..40 table is hya_limb2_nonzero.v :108-201)                               *)
Definition kwA (k : Z) : Z :=
  if Z.eqb k 38 then UA38
  else if Z.eqb k 39 then UA39
  else if Z.eqb k 40 then UA40
  else 0%Z.

Definition kwB (k : Z) : Z :=
  if Z.eqb k 38 then UB38
  else if Z.eqb k 39 then UB39
  else if Z.eqb k 40 then UB40
  else 0%Z.

(* the table faces compute to the pinned literals at all three rows *)
Example cross_kw_38 : kwA 38 = UA38 /\ kwB 38 = UB38.
Proof. vm_compute. split. reflexivity. reflexivity. Qed.

Example cross_kw_39 : kwA 39 = UA39 /\ kwB 39 = UB39.
Proof. vm_compute. split. reflexivity. reflexivity. Qed.

Example cross_kw_40 : kwA 40 = UA40 /\ kwB 40 = UB40.
Proof. vm_compute. split. reflexivity. reflexivity. Qed.

(* ============================== *)
(* Section D. The in-closure aggregation face: the anchor rows of this   *)
(* file (38, 39, 40) are all zero-free over ALL of Z. The statement      *)
(* enumerates its anchor set explicitly (In k kwin3_rows), so the claim  *)
(* scope is machine-visible; rows 31..37 are NOT claimed here (they are  *)
(* the sibling modules' anchors), rows 21..30 are NOT claimed here (the    *)
(* k = 21..30 window, landed in its own delivery), rows 7..20 are NOT  *)
(* claimed here (the k = 7..20 window), and rows 1..6 are NOT       *)
(* claimed here (the rows-1..6 domain records). This is an         *)
(* engine-extension reading: per-row all-Z facts, zero family-level      *)
(* promotion (honesty note).                                                      *)
(* ============================== *)

Definition kwin3_rows : list Z := 38 :: 39 :: 40 :: nil.

Theorem kwin3_c_agg : forall (k n : Z),
  In k kwin3_rows -> M (kwA k) (kwB k) n <> 0.
(* [unconditional] the three on-closure anchors, one branch per row; the *)
(* table faces compute to the pinned literals (Section C cross bites).   *)
Proof.
  intros k n Hk. unfold kwin3_rows in Hk.
  destruct Hk as [H|[H|[H|Hf]]].
  - subst k. exact (M_38_nz n).
  - subst k. exact (M_39_nz n).
  - subst k. exact (M_40_nz n).
  - contradiction.
Qed.

(* ============================== *)
(* Section D2. The FULL-WINDOW aggregation face k = 31..40: the two      *)
(* sibling k-window modules landed in this delivery (hya_kwin3_a: rows 31..34, *)
(* hya_kwin3_b: rows 35..37, both at the delivery root as top      *)
(* modules; this module: rows 38..40), and the full k = 31..40 window is   *)
(* aggregated here through a 10-row table face. Rows 31..37 carry the    *)
(* SIBLING pins by qualified reference (zero literal duplication); the   *)
(* sibling M faces are conversion-identical to the engine below (all     *)
(* nine modules copied the same engine verbatim), so each branch           *)
(* discharges by conversion. Rows 31..40 are the LAST ten explicit arms  *)
(* of the frozen table (the default arm `_ => 0%Z` closes it beyond 40). *)
(* Still per-row all-Z facts only: a 10-element finite conjunction, NOT  *)
(* a forall-over-rows statement (honesty note).                                   *)
(* ============================== *)

Definition kwin3_all_rows : list Z :=
  31 :: 32 :: 33 :: 34 :: 35 :: 36 :: 37 :: 38 :: 39 :: 40 :: nil.

(* the full-window table face: rows 38..40 carry this file's pins; rows  *)
(* 31..37 carry the sibling pins by qualified reference                  *)
Definition kwin3_ftA (k : Z) : Z :=
  if Z.eqb k 31 then hya_kwin3_a.UA31
  else if Z.eqb k 32 then hya_kwin3_a.UA32
  else if Z.eqb k 33 then hya_kwin3_a.UA33
  else if Z.eqb k 34 then hya_kwin3_a.UA34
  else if Z.eqb k 35 then hya_kwin3_b.UA35
  else if Z.eqb k 36 then hya_kwin3_b.UA36
  else if Z.eqb k 37 then hya_kwin3_b.UA37
  else if Z.eqb k 38 then UA38
  else if Z.eqb k 39 then UA39
  else if Z.eqb k 40 then UA40
  else 0%Z.

Definition kwin3_ftB (k : Z) : Z :=
  if Z.eqb k 31 then hya_kwin3_a.UB31
  else if Z.eqb k 32 then hya_kwin3_a.UB32
  else if Z.eqb k 33 then hya_kwin3_a.UB33
  else if Z.eqb k 34 then hya_kwin3_a.UB34
  else if Z.eqb k 35 then hya_kwin3_b.UB35
  else if Z.eqb k 36 then hya_kwin3_b.UB36
  else if Z.eqb k 37 then hya_kwin3_b.UB37
  else if Z.eqb k 38 then UB38
  else if Z.eqb k 39 then UB39
  else if Z.eqb k 40 then UB40
  else 0%Z.

Theorem kwin3_agg_31_40 : forall (k n : Z),
  In k kwin3_all_rows -> M (kwin3_ftA k) (kwin3_ftB k) n <> 0.
(* [unconditional] the full k=31..40 window over the campaign engine:    *)
(* three branches from this file's releases, seven from the sibling      *)
(* modules by conversion.                                                *)
Proof.
  intros k n Hk. unfold kwin3_all_rows in Hk.
  destruct Hk as [H1|[H2|[H3|[H4|[H5|[H6|[H7|[H8|[H9|[H10|Hf]]]]]]]]]].
  - subst k. exact (hya_kwin3_a.M_31_nz n).
  - subst k. exact (hya_kwin3_a.M_32_nz n).
  - subst k. exact (hya_kwin3_a.M_33_nz n).
  - subst k. exact (hya_kwin3_a.M_34_nz n).
  - subst k. exact (hya_kwin3_b.M_35_nz n).
  - subst k. exact (hya_kwin3_b.M_36_nz n).
  - subst k. exact (hya_kwin3_b.M_37_nz n).
  - subst k. exact (M_38_nz n).
  - subst k. exact (M_39_nz n).
  - subst k. exact (M_40_nz n).
  - contradiction.
Qed.

(* ============================== *)
(* Section D3. The FULL-WINDOW ADJACENCY AGGREGATE face k = 7..40,       *)
(* ordered by the dispatch ruling as the rows-1..40 full-domain closure     *)
(* face: all THREE k-window aggregates - rows 7..20 (the the earlier delivery  *)
(* face kwin_agg_7_20: hya_kwin_a rows 7..11, hya_kwin_b rows 12..16,    *)
(* hya_kwin_c rows 17..20 plus its own row-7 carry), rows 21..30 (the    *)
(* the earlier delivery face kwin2_agg_21_30: hya_kwin2_a rows 21..24,         *)
(* hya_kwin2_b rows 25..27, hya_kwin2_c rows 28..30), and rows 31..40    *)
(* (Section D2, this delivery) - are joined here into one 34-row table face. *)
(* ADJACENCY ACCOUNT: (i) the three windows are ADJACENT and DISJOINT,   *)
(* rows 7..20, 21..30, 31..40, with 20 -> 21 and 30 -> 31 immediate      *)
(* successors, no gap, no overlap; (ii) all 34 anchors ride the SAME M   *)
(* engine and the SAME [-3,3] interface with Cauchy floor 3 at every     *)
(* anchor (the k = 7..20 verdict floor set {3} over rows 7..20; the k = 21..30 verdict floor  *)
(* {3} over rows 21..30; this delivery cross check floor {3} over rows 38..40    *)
(* and the sibling batteries over 31..37); (iii) the band 7..40 is the   *)
(* FULL explicit anchor band of the k-window program over the frozen     *)
(* table: the table carries rows 1..40 and closes with the default arm   *)
(* `_ => 0%Z` beyond 40, so rows 1..6 (the rows-1..6 domain         *)
(* records, landed in their own wave, OUTSIDE this closure) plus the  *)
(* 34 anchors here exhaust the explicit band - but the aggregate is a    *)
(* 34-element finite conjunction over an explicitly In-enumerated list,  *)
(* NOT a forall-over-rows statement, and its adjacency to the rows 1..6  *)
(* landed records does NOT extend it to the full table (the per-pin   *)
(* accumulation gap, the earlier delivery verdict 4.9-2, is unchanged by       *)
(* closure of the band: no normality, distribution, or rate claim; the   *)
(* limb-2 body forall p q stays conjecture-layer, honesty note). Rows 31..37      *)
(* carry the SIBLING pins and rows 7..30 the CROSS-WAVE pins by          *)
(* qualified reference (zero literal duplication); row 7 rides the       *)
(* kwin_c carry (hya_kwin_c.UA7, the k = 7..20 aggregate face's     *)
(* own module). Still per-row all-Z facts only.                          *)
(* ============================== *)

Definition kwin34_all_rows : list Z :=
  7 :: 8 :: 9 :: 10 :: 11 :: 12 :: 13 :: 14 :: 15 :: 16
  :: 17 :: 18 :: 19 :: 20 :: 21 :: 22 :: 23 :: 24 :: 25 :: 26
  :: 27 :: 28 :: 29 :: 30 :: 31 :: 32 :: 33 :: 34 :: 35 :: 36
  :: 37 :: 38 :: 39 :: 40 :: nil.

(* the 34-row table face: rows 38..40 carry this file's pins; every      *)
(* other row carries its home-module pin by qualified reference          *)
Definition kwin34_ftA (k : Z) : Z :=
  if Z.eqb k 7 then hya_kwin_c.UA7
  else if Z.eqb k 8 then hya_kwin_a.UA8
  else if Z.eqb k 9 then hya_kwin_a.UA9
  else if Z.eqb k 10 then hya_kwin_a.UA10
  else if Z.eqb k 11 then hya_kwin_a.UA11
  else if Z.eqb k 12 then hya_kwin_b.UA12
  else if Z.eqb k 13 then hya_kwin_b.UA13
  else if Z.eqb k 14 then hya_kwin_b.UA14
  else if Z.eqb k 15 then hya_kwin_b.UA15
  else if Z.eqb k 16 then hya_kwin_b.UA16
  else if Z.eqb k 17 then hya_kwin_c.UA17
  else if Z.eqb k 18 then hya_kwin_c.UA18
  else if Z.eqb k 19 then hya_kwin_c.UA19
  else if Z.eqb k 20 then hya_kwin_c.UA20
  else if Z.eqb k 21 then hya_kwin2_a.UA21
  else if Z.eqb k 22 then hya_kwin2_a.UA22
  else if Z.eqb k 23 then hya_kwin2_a.UA23
  else if Z.eqb k 24 then hya_kwin2_a.UA24
  else if Z.eqb k 25 then hya_kwin2_b.UA25
  else if Z.eqb k 26 then hya_kwin2_b.UA26
  else if Z.eqb k 27 then hya_kwin2_b.UA27
  else if Z.eqb k 28 then hya_kwin2_c.UA28
  else if Z.eqb k 29 then hya_kwin2_c.UA29
  else if Z.eqb k 30 then hya_kwin2_c.UA30
  else if Z.eqb k 31 then hya_kwin3_a.UA31
  else if Z.eqb k 32 then hya_kwin3_a.UA32
  else if Z.eqb k 33 then hya_kwin3_a.UA33
  else if Z.eqb k 34 then hya_kwin3_a.UA34
  else if Z.eqb k 35 then hya_kwin3_b.UA35
  else if Z.eqb k 36 then hya_kwin3_b.UA36
  else if Z.eqb k 37 then hya_kwin3_b.UA37
  else if Z.eqb k 38 then UA38
  else if Z.eqb k 39 then UA39
  else if Z.eqb k 40 then UA40
  else 0%Z.

Definition kwin34_ftB (k : Z) : Z :=
  if Z.eqb k 7 then hya_kwin_c.UB7
  else if Z.eqb k 8 then hya_kwin_a.UB8
  else if Z.eqb k 9 then hya_kwin_a.UB9
  else if Z.eqb k 10 then hya_kwin_a.UB10
  else if Z.eqb k 11 then hya_kwin_a.UB11
  else if Z.eqb k 12 then hya_kwin_b.UB12
  else if Z.eqb k 13 then hya_kwin_b.UB13
  else if Z.eqb k 14 then hya_kwin_b.UB14
  else if Z.eqb k 15 then hya_kwin_b.UB15
  else if Z.eqb k 16 then hya_kwin_b.UB16
  else if Z.eqb k 17 then hya_kwin_c.UB17
  else if Z.eqb k 18 then hya_kwin_c.UB18
  else if Z.eqb k 19 then hya_kwin_c.UB19
  else if Z.eqb k 20 then hya_kwin_c.UB20
  else if Z.eqb k 21 then hya_kwin2_a.UB21
  else if Z.eqb k 22 then hya_kwin2_a.UB22
  else if Z.eqb k 23 then hya_kwin2_a.UB23
  else if Z.eqb k 24 then hya_kwin2_a.UB24
  else if Z.eqb k 25 then hya_kwin2_b.UB25
  else if Z.eqb k 26 then hya_kwin2_b.UB26
  else if Z.eqb k 27 then hya_kwin2_b.UB27
  else if Z.eqb k 28 then hya_kwin2_c.UB28
  else if Z.eqb k 29 then hya_kwin2_c.UB29
  else if Z.eqb k 30 then hya_kwin2_c.UB30
  else if Z.eqb k 31 then hya_kwin3_a.UB31
  else if Z.eqb k 32 then hya_kwin3_a.UB32
  else if Z.eqb k 33 then hya_kwin3_a.UB33
  else if Z.eqb k 34 then hya_kwin3_a.UB34
  else if Z.eqb k 35 then hya_kwin3_b.UB35
  else if Z.eqb k 36 then hya_kwin3_b.UB36
  else if Z.eqb k 37 then hya_kwin3_b.UB37
  else if Z.eqb k 38 then UB38
  else if Z.eqb k 39 then UB39
  else if Z.eqb k 40 then UB40
  else 0%Z.

Theorem kwin_agg_7_40 : forall (k n : Z),
  In k kwin34_all_rows -> M (kwin34_ftA k) (kwin34_ftB k) n <> 0.
(* [unconditional] the full k=7..40 adjacency aggregate over the         *)
(* campaign engine: three branches from this file's releases, seven from *)
(* the same-delivery siblings by conversion, twenty-four from the two prior  *)
(* waves' modules by conversion. A 34-element finite conjunction - the   *)
(* overreading ban rides: NOT a forall-over-rows statement (honesty note).        *)
Proof.
  intros k n Hk. unfold kwin34_all_rows in Hk.
  destruct Hk as [H1|[H2|[H3|[H4|[H5|[H6|[H7|[H8|[H9|[H10|[H11|[H12|[H13|[H14|[H15|[H16|[H17|[H18|[H19|[H20|[H21|[H22|[H23|[H24|[H25|[H26|[H27|[H28|[H29|[H30|[H31|[H32|[H33|[H34|Hf]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  - subst k. exact (hya_kwin_c.M_7_nz n).
  - subst k. exact (hya_kwin_a.M_8_nz n).
  - subst k. exact (hya_kwin_a.M_9_nz n).
  - subst k. exact (hya_kwin_a.M_10_nz n).
  - subst k. exact (hya_kwin_a.M_11_nz n).
  - subst k. exact (hya_kwin_b.M_12_nz n).
  - subst k. exact (hya_kwin_b.M_13_nz n).
  - subst k. exact (hya_kwin_b.M_14_nz n).
  - subst k. exact (hya_kwin_b.M_15_nz n).
  - subst k. exact (hya_kwin_b.M_16_nz n).
  - subst k. exact (hya_kwin_c.M_17_nz n).
  - subst k. exact (hya_kwin_c.M_18_nz n).
  - subst k. exact (hya_kwin_c.M_19_nz n).
  - subst k. exact (hya_kwin_c.M_20_nz n).
  - subst k. exact (hya_kwin2_a.M_21_nz n).
  - subst k. exact (hya_kwin2_a.M_22_nz n).
  - subst k. exact (hya_kwin2_a.M_23_nz n).
  - subst k. exact (hya_kwin2_a.M_24_nz n).
  - subst k. exact (hya_kwin2_b.M_25_nz n).
  - subst k. exact (hya_kwin2_b.M_26_nz n).
  - subst k. exact (hya_kwin2_b.M_27_nz n).
  - subst k. exact (hya_kwin2_c.M_28_nz n).
  - subst k. exact (hya_kwin2_c.M_29_nz n).
  - subst k. exact (hya_kwin2_c.M_30_nz n).
  - subst k. exact (hya_kwin3_a.M_31_nz n).
  - subst k. exact (hya_kwin3_a.M_32_nz n).
  - subst k. exact (hya_kwin3_a.M_33_nz n).
  - subst k. exact (hya_kwin3_a.M_34_nz n).
  - subst k. exact (hya_kwin3_b.M_35_nz n).
  - subst k. exact (hya_kwin3_b.M_36_nz n).
  - subst k. exact (hya_kwin3_b.M_37_nz n).
  - subst k. exact (M_38_nz n).
  - subst k. exact (M_39_nz n).
  - subst k. exact (M_40_nz n).
  - contradiction.
Qed.

(* ============================== *)
(* Section E. The carrier-face generators and the per-row linformR       *)
(* consumption faces (hya_sp_c :554-586 shapes verbatim, through         *)
(* hya_kwin2_c.v :695-753).                                              *)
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

Corollary linform_38_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA38 UB38 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA38 UB38 M_38_nz). Qed.

Corollary linform_38_nz_z : forall n : Z, n <> 0 -> linformR UA38 UB38 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA38 UB38 M_38_nz). Qed.

Corollary linform_39_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA39 UB39 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA39 UB39 M_39_nz). Qed.

Corollary linform_39_nz_z : forall n : Z, n <> 0 -> linformR UA39 UB39 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA39 UB39 M_39_nz). Qed.

Corollary linform_40_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA40 UB40 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA40 UB40 M_40_nz). Qed.

Corollary linform_40_nz_z : forall n : Z, n <> 0 -> linformR UA40 UB40 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA40 UB40 M_40_nz). Qed.

(* ============================== *)
(* Section F. In-piece negative controls (each command must fail; the    *)
(* compile stays rc 0 because Fail catches the failure). External cross-check         *)
(* controls: NC1 toy-root detector, NC2 narrow-bound trap, NC3           *)
(* transcription guard, NC4 identity refuted (cross-check,        *)
(* nc_fired = 4).                                                        *)
(* ============================== *)

(* NC1: the row-38 constant term is c0_38, not zero *)
Fail Check (eq_refl : Z.eqb (M UA38 UB38 0) 0 = true).

(* NC2: the row-40 Cauchy bound is 3, not 2 (a too-narrow domain claim)  *)
Fail Check (eq_refl : (cnum UA40 UB40 / cden UA40) = 2%Z).

(* NC3: 3 sits inside the row-39 sweep and is not a root *)
Fail Check (eq_refl : Z.eqb (M UA39 UB39 3) 0 = true).

(* NC4: scanner non-vacuity at this piece's domain: the toy family       *)
(* (318, -2457) HAS the root n = 1 (8*318 = 2544), so the claim that it  *)
(* has no root must fail                                                 *)
Fail Check (eq_refl : Z.eqb (M 318 (-2457) 1) 0 = false).

(* ============================== *)
(* Section G. Assumption audit: assumptions printed for every load-       *)
(* bearing statement (final cross-module form: 23 statements; the        *)
(* self-contained first cast printed 21, before kwin3_agg_31_40 and      *)
(* kwin_agg_7_40 existed).                                               *)
(* ============================== *)

Print Assumptions M_expand.
Print Assumptions M_split.
Print Assumptions root_divides.
Print Assumptions cauchy_mul.
Print Assumptions cauchy_bound.
Print Assumptions zseq_In.
Print Assumptions sweepb_gen_sound.
Print Assumptions linformR_eq.
Print Assumptions M_38_nz.
Print Assumptions root_div_38.
Print Assumptions M_39_nz.
Print Assumptions root_div_39.
Print Assumptions M_40_nz.
Print Assumptions root_div_40.
Print Assumptions kwin3_c_agg.
Print Assumptions kwin3_agg_31_40.
Print Assumptions kwin_agg_7_40.
Print Assumptions linform_38_nz_nat.
Print Assumptions linform_38_nz_z.
Print Assumptions linform_39_nz_nat.
Print Assumptions linform_39_nz_z.
Print Assumptions linform_40_nz_nat.
Print Assumptions linform_40_nz_z.
