(* ===================================================================== *)
(* hya_kwin4_c.v - k-window assembly rows 48..50: three new anchors on    *)
(* the SAME Cauchy [-3,3] engine as hya_sp_c.v row 7 (carried verbatim    *)
(* through the kwin chain), plus the aggregation faces and form ledger.   *)
(*                                                                        *)
(* Mission. The dispatcher window opens rows 41..50 BEYOND the frozen     *)
(*   table band: rows 41..50 carry NO frozen arms, so the pins are the    *)
(*   assembly-domain continuation Qnum(Qred(planb4_g1_aq/bq k)) on the    *)
(*   planb4 general-n face. TWO DISJOINT ROUTES agree per pin: route 1, an *)
(*   independent reimplementation byte-matching the frozen table on ALL   *)
(*   rows 1..40 (trap rows included); route 2, the canonical Coq face     *)
(*   itself (the qintb integrality bite AND the Qnum literal bite per     *)
(*   point). Each row k in {48, 49, 50}: SAME [-3,3] Cauchy interface,    *)
(*   bound floor 3, 7-point sweep zero-free, so M_k_nz : forall n : Z,    *)
(*   M UAk UBk n <> 0 is unconditional (the M_7_nz proof shape). The      *)
(*   in-closure aggregate kwin4_c_agg enumerates {48, 49, 50} explicitly; *)
(*   the window and full-window aggregates ride the sibling modules (final *)
(*   form). Honesty note: clear is not regular; no normality, distribution, *)
(*   or rate claim; per-row facts never promoted; profiles stay band-scoped. *)
(*   Form ledger: form 1 self-contained (anchors + agg), audit-closed first; *)
(*   form 2 final (+ twelve Requires + two aggregates), authoritative record. *)
(* Dependencies. Rocq Stdlib (ZArith, Lia, List); the Requires below ship as written. *)
(* Constructivity. Zero axiom, admit, Hypothesis carrier, Parameter,      *)
(*   Variable, Section, Coq.Reals, classical logic; four in-file Fail Check *)
(*   negative controls.                                                   *)
(* Build. coqc (Rocq 9.3) -Q <module root> "" hya_kwin4_c.v in the        *)
(*   shipped dependency order.                                            *)
(* References. hya_kwin3_c.v:150-462 (the engine, verbatim); the pin chain *)
(*   faces planb4_g1_rs_assembly.v:99-125 and siblings.                   *)
(* ===================================================================== *)

From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.

(* FINAL FORM ONLY: the twelve k-window modules of the two ordered       *)
(* aggregation faces (self-contained first cast: these Requires were     *)
(* absent; see the form ledger above).  Qualified access only (no       *)
(* Import: zero namespace collision with the verbatim engine below);    *)
(* the twelve M faces are conversion-identical to the engine since all  *)
(* fifteen modules copied it verbatim; no LIVE tree Require anywhere.     *)
(* Require hya_kwin4_a.                                                 *)
(* Require hya_kwin4_b.                                                 *)
(* Require hya_kwin_a.                                                  *)
(* Require hya_kwin_b.                                                  *)
(* Require hya_kwin_c.                                                  *)
(* Require hya_kwin2_a.                                                 *)
(* Require hya_kwin2_b.                                                 *)
(* Require hya_kwin2_c.                                                 *)
(* Require hya_kwin3_a.                                                 *)
(* Require hya_kwin3_b.                                                 *)
(* Require hya_kwin3_c.                                                 *)

Open Scope Z_scope.

(* ============================== *)
(* Section A. The kernel quartic family and the Cauchy engine (verbatim *)
(* copies from hya_kwin3_c.v:150-462, itself verbatim *)
(* from hya_kwin2_c.v:95-423, from                    *)
(* hya_kwin_c.v:99-404, from                          *)
(* hya_sp_c.v:84-389; line anchors given).            *)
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
(* Section C. The three new anchors k = 48..50 (this module's window, the  *)
(* FIRST three assembly-domain rows BEYOND the frozen table band: rows   *)
(* 41..50 carry NO frozen arms (the table closes with the default arm  *)
(* `_ => 0%Z` beyond 40), so these pins are the assembly-domain          *)
(* continuation cast on the planb4 general-n face (see the Mission       *)
(* header: two disjoint routes, 1..40 chain validation, integrality      *)
(* census).  Pin literals are the route-1/route-2 agreed values (work/   *)
(* kwin4c_pins_route1.txt; work/scratch/kwin4c_pin_probe.v rc0 = the     *)
(* canonical-route bite; the cross check re-extracts them mechanically from  *)
(* THIS file's bytes - NC3 guards the transcription trap).  Each row:    *)
(* SAME [-3,3] Cauchy interface, bound floor 3, nonzero remainder,       *)
(* 7-point sweep zero-free, so M_k_nz is unconditional.  Rows 41..47    *)
(* stay in the sibling modules' windows; the limb-2 body stays             *)
(* conjecture-layer.                                                     *)
(* ============================== *)

(* assembly row 48 *)
Definition UA48 : Z := 46013920471862198052267832348282780777038684133010503768805415105934818928234892263641544768530002399091844252417146704131563212201721058456352418596407053004069035771226567055755326314334548795828504925647562241086024838382813599083087790080.
Definition UB48 : Z := (-14646685788268451813335777963805981541958881947941429207476597845924153898426950721411135769629359764994168696369801072594990683781147335778704283115555037684221466745147846574910812273755682652095257216844279458111394012212989154540199840000)%Z.

Example ua48_nz : UA48 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.

(* the constant-term face c0_48 = 120*UA48 + 376*UB48 *)
Definition c0_48 : Z := 14516600234525884457887367402884633468102483535283070245449022644696405579653600386398322842961016253213880455012401200071088362495128761969479780120152191221012796371597734524173742788009178311603877544258392680438832013853709782855394969600.

Example m0_48_lit : 120 * UA48 + 376 * UB48 = c0_48.
Proof. vm_compute. reflexivity. Qed.

Example M_48_0 : M UA48 UB48 0 = c0_48.
Proof. vm_compute. reflexivity. Qed.

(* the Cauchy bound at row 48 evaluates to 3 (cross-check parity with cb_7) *)
Example cb_48 : cnum UA48 UB48 / cden UA48 = 3%Z.
Proof. vm_compute. reflexivity. Qed.

(* the row-48 sweep cross check: 7 points, zero-free *)
Example sweepb_48_true : sweepb_gen UA48 UB48 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem M_48_nz : forall n : Z, M UA48 UB48 n <> 0.
(* [unconditional] the row-48 release: any integer root satisfies the    *)
(* Cauchy bound 3, hence sits in the 7-point sweep, hence is excluded.   *)
(* Proof shape = M_7_nz (hya_sp_c :537-545; the k = 7..20 modules rows 7..20,    *)
(* the k = 21..30 modules rows 21..30, the k = 31..40 modules rows 31..40).                *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA48 UB48 n ua48_nz Hz) as Hcb.
  rewrite cb_48 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA48 UB48 (-3) 7 n sweepb_48_true Hin Hz).
Qed.

(* the per-row integer-root residual face (SP-3 downgrade carrier) *)
Lemma root_div_48 : forall r : Z, M UA48 UB48 r = 0 -> (r | c0_48).
(* [unconditional] root_divides instantiation; residual face only *)
Proof. intros r H. exact (root_divides UA48 UB48 r H). Qed.

(* assembly row 49 *)
Definition UA49 : Z := 1047964960847155469265221800393850229930212287751431580022767275873515673310131099335940088943636419676624581994199835653227246400439734040909909458302233876003672505491473779353779224373656644369815567012052542455494108432572344261279850624173735936.
Definition UB49 : Z := (-333577607411858704748238212295881871941392025636100041503763854595925537331352905048730373337293960834438781195650477662841270828410896535865366085656547767075897955961886826947356554899614964228033848127526125528152927152137484243026621349469568000)%Z.

Example ua49_nz : UA49 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.

Definition c0_49 : Z := 330614914799783326489048224010443741662072890998173997316863776753878760627039621990190298413841087445968109739400677158951736570270987423811486789406104699903069217307406590247442282583570774637141145496481896073792402704987235975572447500290744320.

Example m0_49_lit : 120 * UA49 + 376 * UB49 = c0_49.
Proof. vm_compute. reflexivity. Qed.

Example M_49_0 : M UA49 UB49 0 = c0_49.
Proof. vm_compute. reflexivity. Qed.

Example cb_49 : cnum UA49 UB49 / cden UA49 = 3%Z.
Proof. vm_compute. reflexivity. Qed.

Example sweepb_49_true : sweepb_gen UA49 UB49 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem M_49_nz : forall n : Z, M UA49 UB49 n <> 0.
(* [unconditional] the row-49 release; same shape. *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA49 UB49 n ua49_nz Hz) as Hcb.
  rewrite cb_49 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA49 UB49 (-3) 7 n sweepb_49_true Hin Hz).
Qed.

Lemma root_div_49 : forall r : Z, M UA49 UB49 r = 0 -> (r | c0_49).
(* [unconditional] root_divides instantiation; residual face only *)
Proof. intros r H. exact (root_divides UA49 UB49 r H). Qed.

(* assembly row 50 *)
Definition UA50 : Z := 111090643388698198627758574084458678534128757003224103849703370618510806584081460935606799211587354941948201151511892719962291178167112001161657907308184157993573570270809326580339273781268147107063360893333283123699188224440769992312943387200620264972877824.
Definition UB50 : Z := (-35361250053140601243578684434287830829478509638511207272683284764966246554923388748375513120315763135124361868441466267465080433482794248008188865334546944367461378822316775030769690332708523907304317538562006207787322645891525764486852190721830321134848000)%Z.

Example ua50_nz : UA50 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.

Definition c0_50 : Z := 35047186662917767745443542842817032211531216306678527435489402593988085438581142883622972151755654227024075647435809828604698390522802888319935511192447877063349995306011778071309288653772663701179912700679640715869272077678711630496782752666231050042490880.

Example m0_50_lit : 120 * UA50 + 376 * UB50 = c0_50.
Proof. vm_compute. reflexivity. Qed.

Example M_50_0 : M UA50 UB50 0 = c0_50.
Proof. vm_compute. reflexivity. Qed.

Example cb_50 : cnum UA50 UB50 / cden UA50 = 3%Z.
Proof. vm_compute. reflexivity. Qed.

Example sweepb_50_true : sweepb_gen UA50 UB50 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem M_50_nz : forall n : Z, M UA50 UB50 n <> 0.
(* [unconditional] the row-50 release; same shape. *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA50 UB50 n ua50_nz Hz) as Hcb.
  rewrite cb_50 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA50 UB50 (-3) 7 n sweepb_50_true Hin Hz).
Qed.

Lemma root_div_50 : forall r : Z, M UA50 UB50 r = 0 -> (r | c0_50).
(* [unconditional] root_divides instantiation; residual face only *)
Proof. intros r H. exact (root_divides UA50 UB50 r H). Qed.

(* the on-closure excerpt of the assembly row face (hya_kwin_c.v        *)
(* :631-645, hya_kwin2_c.v :559-569 and hya_kwin3_c.v :598-612 shapes;  *)
(* this face carries the three anchor rows of THIS file, default 0      *)
(* outside; the frozen rows 1..40 table is hya_limb2_nonzero.v :108-201 and  *)
(* the assembly-domain continuation beyond 40 is the planb4 chain,      *)
(* NOT a table)                                                          *)
Definition kwA (k : Z) : Z :=
  if Z.eqb k 48 then UA48
  else if Z.eqb k 49 then UA49
  else if Z.eqb k 50 then UA50
  else 0%Z.

Definition kwB (k : Z) : Z :=
  if Z.eqb k 48 then UB48
  else if Z.eqb k 49 then UB49
  else if Z.eqb k 50 then UB50
  else 0%Z.

(* the table faces compute to the pinned literals at all three rows *)
Example cross_kw_48 : kwA 48 = UA48 /\ kwB 48 = UB48.
Proof. vm_compute. split. reflexivity. reflexivity. Qed.

Example cross_kw_49 : kwA 49 = UA49 /\ kwB 49 = UB49.
Proof. vm_compute. split. reflexivity. reflexivity. Qed.

Example cross_kw_50 : kwA 50 = UA50 /\ kwB 50 = UB50.
Proof. vm_compute. split. reflexivity. reflexivity. Qed.

(* ============================== *)
(* Section D. The in-closure aggregation face: the anchor rows of this   *)
(* file (48, 49, 50) are all zero-free over ALL of Z. The statement      *)
(* enumerates its anchor set explicitly (In k kwin4_rows), so the claim  *)
(* scope is machine-visible; rows 41..47 are NOT claimed here (they are  *)
(* the sibling modules' anchors), rows 31..40 are NOT claimed here (the   *)
(* k = 31..40 window, landed in its own delivery), rows 21..30 are    *)
(* NOT claimed here (the k = 21..30 window), rows 7..20 are NOT     *)
(* claimed here (the k = 7..20 window), and rows 1..6 are NOT      *)
(* claimed here (the rows-1..6 domain records). This is an         *)
(* engine-extension reading: per-row all-Z facts, zero family-level      *)
(* promotion (honesty note).                                                      *)
(* ============================== *)

Definition kwin4_rows : list Z := 48 :: 49 :: 50 :: nil.

Theorem kwin4_c_agg : forall (k n : Z),
  In k kwin4_rows -> M (kwA k) (kwB k) n <> 0.
(* [unconditional] the three on-closure anchors, one branch per row; the *)
(* table faces compute to the pinned literals (Section C cross bites).   *)
Proof.
  intros k n Hk. unfold kwin4_rows in Hk.
  destruct Hk as [H|[H|[H|Hf]]].
  - subst k. exact (M_48_nz n).
  - subst k. exact (M_49_nz n).
  - subst k. exact (M_50_nz n).
  - contradiction.
Qed.

(* ============================== *)
(* Sections D2/D3 (the k = 41..50 window aggregate and the FULL-WINDOW   *)
(* k = 7..50 adjacency aggregate comparison) are FINAL-FORM sections:   *)
(* they ride the sibling and cross-delivery Requires and land with form 2   *)
(* (see the form ledger in the header).  The self-contained first cast   *)
(* ends its claim scope at Section D (rows 48..50 only).                 *)
(* ============================== *)

(* ============================== *)
(* Section E. The carrier-face generators and the per-row linformR       *)
(* consumption faces (hya_sp_c :554-586 shapes verbatim, through         *)
(* hya_kwin3_c.v :882-945).                                              *)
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

Corollary linform_48_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA48 UB48 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA48 UB48 M_48_nz). Qed.

Corollary linform_48_nz_z : forall n : Z, n <> 0 -> linformR UA48 UB48 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA48 UB48 M_48_nz). Qed.

Corollary linform_49_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA49 UB49 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA49 UB49 M_49_nz). Qed.

Corollary linform_49_nz_z : forall n : Z, n <> 0 -> linformR UA49 UB49 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA49 UB49 M_49_nz). Qed.

Corollary linform_50_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA50 UB50 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA50 UB50 M_50_nz). Qed.

Corollary linform_50_nz_z : forall n : Z, n <> 0 -> linformR UA50 UB50 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA50 UB50 M_50_nz). Qed.

(* ============================== *)
(* Section F. In-piece negative controls (each command must fail; the    *)
(* compile stays rc 0 because Fail catches the failure). External cross-check         *)
(* controls: NC1 toy-root detector, NC2 narrow-bound trap, NC3           *)
(* transcription guard, NC4 identity refuted (cross-check,        *)
(* nc_fired = 4).                                                        *)
(* ============================== *)

(* NC1: the row-48 constant term is c0_48, not zero *)
Fail Check (eq_refl : Z.eqb (M UA48 UB48 0) 0 = true).

(* NC2: the row-50 Cauchy bound is 3, not 2 (a too-narrow domain claim)  *)
Fail Check (eq_refl : (cnum UA50 UB50 / cden UA50) = 2%Z).

(* NC3: 3 sits inside the row-49 sweep and is not a root *)
Fail Check (eq_refl : Z.eqb (M UA49 UB49 3) 0 = true).

(* NC4: scanner non-vacuity at this piece's domain: the toy family       *)
(* (318, -2457) HAS the root n = 1 (8*318 = 2544), so the claim that it  *)
(* has no root must fail                                                 *)
Fail Check (eq_refl : Z.eqb (M 318 (-2457) 1) 0 = false).

(* ============================== *)
(* Section G. Assumption audit: assumptions printed for every load-       *)
(* bearing statement (self-contained first cast: 22 statements; the      *)
(* final form adds the two aggregation faces, see the form ledger).      *)
(* ============================== *)

Print Assumptions M_expand.
Print Assumptions M_split.
Print Assumptions root_divides.
Print Assumptions cauchy_mul.
Print Assumptions cauchy_bound.
Print Assumptions zseq_In.
Print Assumptions sweepb_gen_sound.
Print Assumptions linformR_eq.
Print Assumptions M_48_nz.
Print Assumptions root_div_48.
Print Assumptions M_49_nz.
Print Assumptions root_div_49.
Print Assumptions M_50_nz.
Print Assumptions root_div_50.
Print Assumptions kwin4_c_agg.
Print Assumptions linform_48_nz_nat.
Print Assumptions linform_48_nz_z.
Print Assumptions linform_49_nz_nat.
Print Assumptions linform_49_nz_z.
Print Assumptions linform_50_nz_nat.
Print Assumptions linform_50_nz_z.
