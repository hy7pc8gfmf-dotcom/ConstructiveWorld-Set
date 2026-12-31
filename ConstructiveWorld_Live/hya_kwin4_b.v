(* ===================================================================== *)
(* hya_kwin4_b.v - k-window fourth window, anchors k = 44..47: Cauchy     *)
(* engine extension to the ZZ2020 calibration rows beyond the frozen band. *)
(* Self-contained; the live-chain cross bites ride the companion chain file. *)
(*                                                                        *)
(* Mission. The per-row quartic-channel road is extended from the certified *)
(*   windows k = 7..20, 21..30, 31..40 to the four-anchor window k = 44..47. *)
(*   Each anchor k pins (UAk, UBk) = the ZZ2020 calibration pair A(k), B(k): *)
(*   row 44 is the doubly-verified extension point of                     *)
(*   planb5_u5c3_extwin_cert.v (byte-identical), rows 45..47 are newly    *)
(*   computed by the mechanical generator whose whole pipeline was validated *)
(*   byte-exact against 41 known rows (the frozen band 1..40), the six    *)
(*   certified zz_r_k/zz_s_k bridge tables and the n = 44 live pair, plus *)
(*   the Machin-pi magnitude band at every anchor. Each anchor computes its *)
(*   Cauchy bound cb_k (floor 3, nonzero remainder), runs the same 7-point *)
(*   sweep over [-3,3], and releases M_k_nz : forall n : Z, M UAk UBk n   *)
(*   <> 0; the window theorem closes [44,47] through the window table face. *)
(*   Honesty note: engine extension, supply faces only; no normality,     *)
(*   distribution, or rate claim; per-pin accumulation is not the universal *)
(*   statement; rows 41..43 and 48..50 are the sibling modules' slices.   *)
(* Dependencies. Rocq Stdlib only; the companion chain file carries the live-chain bites. *)
(* Constructivity. Zero axiom, admit, Hypothesis carrier, Parameter,      *)
(*   Variable, Section, Coq.Reals, classical logic; six in-file Fail Check *)
(*   negative controls.                                                   *)
(* Build. coqc (Rocq 9.3) -Q <module root> "" hya_kwin4_b.v (Stdlib       *)
(*   closure).                                                            *)
(* References. hya_kwin3_a.v :116-434 (the engine, verbatim); row 44 from *)
(*   planb5_u5c3_extwin_cert.v :62-76; rows 45..47 from the generator; the *)
(*   assembly legs planb4_g1_ab_def.v :47/:50/:54.                        *)
(* ===================================================================== *)


From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.
(* engine imports end; this piece requires nothing else (kwin3_a :56-57 *)
(* self-containment discipline; the LIVE-chain face is the companion    *)
(* hya_kwin4_b_chain.v plus the cross check's mechanical three-way byte     *)
(* compare against the LIVE sources) *)

Open Scope Z_scope.

(* ============================== *)
(* Section A. The kernel quartic family and the Cauchy engine (verbatim *)
(* copies from s1/hya_kwin3_a.v :116-434; kwin3_a itself  *)
(* carries s1/hya_kwin2_a.v :101-425 verbatim, which is   *)
(* itself verbatim from s1/hya_kwin_a.v :97-415, which is *)
(* itself the hya_sp_c.v faces).                       *)
(* ============================== *)

Definition D1 (j : Z) : Z := 8 * j + 1.            (* kwin3_a :116 *)
Definition D4 (j : Z) : Z := 8 * j + 4.            (* kwin3_a :117 *)
Definition D5 (j : Z) : Z := 8 * j + 5.            (* kwin3_a :118 *)
Definition D6 (j : Z) : Z := 8 * j + 6.            (* kwin3_a :119 *)

(* the odd part of the BBP block denominator (kwin3_a :122) *)
Definition D_odd (j : Z) : Z := D1 j * (2 * j + 1) * D5 j * (4 * j + 3).

(* the block numerator with BBP weights (4, -2, -1, -1) (kwin3_a :125-127) *)
Definition p_bbp (j : Z) : Z :=
  4 * D4 j * D5 j * D6 j - 2 * D1 j * D5 j * D6 j
  - D1 j * D4 j * D6 j - D1 j * D4 j * D5 j.

(* the kernel quartic: A-channel plus B-channel (kwin3_a :130) *)
Definition M (a b n : Z) : Z := 8 * a * D_odd n + b * p_bbp n.

(* canonical family spots (kwin3_a :133-142) *)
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

(* [unconditional] the explicit quartic expansion (kwin3_a :145-151) *)
Theorem M_expand : forall a b n : Z,
  M a b n = 4096 * a * (n * n * n * n)
          + 8192 * a * (n * n * n)
          + (5696 * a + 960 * b) * (n * n)
          + (1552 * a + 1208 * b) * n
          + (120 * a + 376 * b).
Proof. intros a b n. unfold M, D_odd, p_bbp, D1, D4, D5, D6. ring. Qed.

(* the W face: the quartic splits as M a b r = r * W a b r + c0 *)
(* (kwin3_a :154-156) *)
Definition W (a b r : Z) : Z :=
  4096 * a * (r * r * r) + 8192 * a * (r * r)
  + (5696 * a + 960 * b) * r + (1552 * a + 1208 * b).

Lemma M_split : forall a b r : Z,
  M a b r = r * W a b r + (120 * a + 376 * b).
(* [unconditional] kwin3_a :158-161 *)
Proof. intros a b r. unfold M, W, D_odd, p_bbp, D1, D4, D5, D6. ring. Qed.

Theorem root_divides : forall a b r : Z,
  M a b r = 0 -> (r | (120 * a + 376 * b)).
(* [unconditional] kwin3_a :163-171; the per-pin residual carrier *)
Proof.
  intros a b r H. rewrite M_split in H.
  exists (- W a b r)%Z.
  replace ((- W a b r) * r) with (-(W a b r * r)) by ring.
  lia.
Qed.

Lemma abs_ge1 : forall k : Z, k <> 0 -> 1 <= Z.abs k.
(* [unconditional] kwin3_a :173-177 *)
Proof.
  intros k Hk. destruct (Z.abs_spec k) as [[H1 H2] | [H1 H2]]; lia.
Qed.

(* SP-6 discipline: the deterministic monotonicity ladders (kwin3_a *)
(* :179-218; nia is absent from this piece by construction). *)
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

(* the Cauchy numerator/denominator (kwin3_a :221-225) *)
Definition cnum (a b : Z) : Z :=
  8192 * Z.abs a + Z.abs (5696 * a + 960 * b)
  + Z.abs (1552 * a + 1208 * b) + Z.abs (120 * a + 376 * b).

Definition cden (a : Z) : Z := 4096 * Z.abs a.

Lemma cnum_nonneg : forall a b : Z, 0 <= cnum a b.
(* [unconditional] kwin3_a :227-229 *)
Proof. intros a b. unfold cnum. lia. Qed.

Lemma cden_pos : forall a : Z, a <> 0 -> 0 < cden a.
(* [unconditional] kwin3_a :231-242 *)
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
(* [unconditional] kwin3_a :244-356 (the triangle chain; the N equalities *)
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
(* [unconditional] kwin3_a :358-377 *)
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
(* [unconditional] kwin3_a :379-390 (Z.div floor; the integer sweep      *)
(* domain is [-floor, floor]).                                          *)
Proof.
  intros a b r Ha Hm.
  pose proof (cauchy_mul a b r Ha Hm) as H.
  apply Z.div_le_lower_bound.
  - apply cden_pos. exact Ha.
  - replace (cden a * Z.abs r) with (Z.abs r * cden a) by ring.
    exact H.
Qed.

(* the scan-domain machinery (kwin3_a :393-411) *)
Fixpoint zseq (lo : Z) (cnt : nat) : list Z :=
  match cnt with
  | O => nil
  | S c' => lo :: zseq (lo + 1) c'
  end.

Lemma zseq_In : forall cnt : nat, forall lo c : Z,
  lo <= c -> c <= lo + Z.of_nat cnt - 1 -> In c (zseq lo cnt).
(* [unconditional] kwin3_a :399-408 *)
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
(* [unconditional] kwin3_a :413-421 *)
Proof.
  intros a b lo cnt c Hs Hin.
  pose proof (proj1 (forallb_forall _ _) Hs) as Hall.
  specialize (Hall c Hin). cbv beta in Hall.
  intro Hz. rewrite Hz in Hall. simpl in Hall. discriminate Hall.
Qed.

(* the campaign linform face (hya_limb2_nonzero.v :100-101 verbatim shape;   *)
(* kwin3_a :425-426) *)
Definition lfsf (A B : nat -> Z) (p : Z) (q n : nat) : Z :=
  A n * Z.of_nat q + B n * p.

(* the pinned-row carrier face (kwin3_a :429-430 linformR verbatim) *)
Definition linformR (a b n : Z) : Z :=
  a * n * (8 * D_odd n) + b * n * p_bbp n.

Lemma linformR_eq : forall a b n : Z, linformR a b n = n * M a b n.
(* [unconditional] kwin3_a :432-434 *)
Proof. intros a b n. unfold linformR, M. ring. Qed.

(* ============================== *)
(* Section B. The window pins: ZZ2020 calibration rows 44..47.  Row 44  *)
(* is the LIVE extwin pair byte-identical (Section B2 bites it); rows    *)
(* 45..47 are this module's generator output (validated against 41 known  *)
(* rows plus the magnitude band; no LIVE row exists there).  The window  *)
(* table ftA/ftB carries exactly rows 44..47 and returns 0 outside: the  *)
(* cap is THIS module's dispatch boundary, not an absence claim.           *)
(* [unconditional]                                                      *)
(* ============================== *)

Definition UA44 : Z := 22609249443517065326730524672222971139740359111382579347265754575004671993461901853384416766782692596045207624429359081530101354062646361128499523029089709989146125764883782483690897799478899760050131649331224952015159296.
Definition UB44 : Z := (-7196747617066849641395044252287707900357657332554179848655982765193550893378537337014724660256508088907095948818919585133102098127620044242316061925741402104447482293400828526919868824079369324017839893248043059298848000)%Z.
Definition UA45 : Z := 16457854351752467397553730421246798324493026465561456085096885012994901749375230700666045473450887378361561892139390268339839558790648498987736263216300779634068881530121613732585993180033825583687162184407577341149529333825536.
Definition UB45 : Z := (-5238697745535731900913400248435656610584807653682823232330039374984847598026489550342898212132923091286115632035040878444686641865659586631180476441073144444984550470653136828599459667486277308042173820801568839778500871168000)%Z.
Definition UA46 : Z := 10524068996686533653001998890878397121862603109192959017074014657746044945020991617478318357086125754363781907161616263628093158780075075951703637455041234470475619508563184683702775175758511804144264693985972542407637877738094723072.
Definition UB46 : Z := (-3349915204525650613033047177119100664923876880611488285412760417609353954045778549372433195794965442698138444973110580411092209355349806317235550992265768273291454198603706849343822315108583360805868925761159923259266878715330336000)%Z.
Definition UA47 : Z := 1834766473891372928087516178635399091474371471992027193487036544855685547157382603044138467080409597659998617369223359563271487373763072056678751597443496560993336745070376782430520847476660230321513116728007075313470025103735848435712.
Definition UB47 : Z := (-584024307478197855474500713228289802855185798050744339758122913112605663946471362302735465997269158154450693017449585623429258369223815390182620156613981945076859827692472401344375033776929447865558744537813772725270410660509798816000)%Z.

(* the window table face (rows 44..47 verbatim, default 0 outside; *)
(* the kwin3_a :460-476 shape at the window rows) *)
Definition ftA (k : nat) : Z :=
  match k with
  | 44%nat => 22609249443517065326730524672222971139740359111382579347265754575004671993461901853384416766782692596045207624429359081530101354062646361128499523029089709989146125764883782483690897799478899760050131649331224952015159296%Z
  | 45%nat => 16457854351752467397553730421246798324493026465561456085096885012994901749375230700666045473450887378361561892139390268339839558790648498987736263216300779634068881530121613732585993180033825583687162184407577341149529333825536%Z
  | 46%nat => 10524068996686533653001998890878397121862603109192959017074014657746044945020991617478318357086125754363781907161616263628093158780075075951703637455041234470475619508563184683702775175758511804144264693985972542407637877738094723072%Z
  | 47%nat => 1834766473891372928087516178635399091474371471992027193487036544855685547157382603044138467080409597659998617369223359563271487373763072056678751597443496560993336745070376782430520847476660230321513116728007075313470025103735848435712%Z
  | _ => 0%Z
  end.

Definition ftB (k : nat) : Z :=
  match k with
  | 44%nat => (-7196747617066849641395044252287707900357657332554179848655982765193550893378537337014724660256508088907095948818919585133102098127620044242316061925741402104447482293400828526919868824079369324017839893248043059298848000)%Z
  | 45%nat => (-5238697745535731900913400248435656610584807653682823232330039374984847598026489550342898212132923091286115632035040878444686641865659586631180476441073144444984550470653136828599459667486277308042173820801568839778500871168000)%Z
  | 46%nat => (-3349915204525650613033047177119100664923876880611488285412760417609353954045778549372433195794965442698138444973110580411092209355349806317235550992265768273291454198603706849343822315108583360805868925761159923259266878715330336000)%Z
  | 47%nat => (-584024307478197855474500713228289802855185798050744339758122913112605663946471362302735465997269158154450693017449585623429258369223815390182620156613981945076859827692472401344375033776929447865558744537813772725270410660509798816000)%Z
  | _ => 0%Z
  end.

(* ============================== *)
(* Section C. The per-anchor faces. For each anchor: the pin is         *)
(* nonzero, the constant-term face c0_k = 120*UAk + 376*UBk, the         *)
(* per-anchor Cauchy bound cb_k (floor, with its remainder face; all    *)
(* four read floor 3, the SAME [-3,3] scan domain), and the 7-point     *)
(* sweep is zero-free. [unconditional]                                  *)
(* ============================== *)

Example cross_tA_44 : ftA 44%nat = UA44.
Proof. reflexivity. Qed.
Example cross_tB_44 : ftB 44%nat = UB44.
Proof. reflexivity. Qed.

Example cross_tA_45 : ftA 45%nat = UA45.
Proof. reflexivity. Qed.
Example cross_tB_45 : ftB 45%nat = UB45.
Proof. reflexivity. Qed.

Example cross_tA_46 : ftA 46%nat = UA46.
Proof. reflexivity. Qed.
Example cross_tB_46 : ftB 46%nat = UB46.
Proof. reflexivity. Qed.

Example cross_tA_47 : ftA 47%nat = UA47.
Proof. reflexivity. Qed.
Example cross_tB_47 : ftB 47%nat = UB47.
Proof. reflexivity. Qed.

Example ua44_nz : UA44 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Example ua45_nz : UA45 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Example ua46_nz : UA46 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Example ua47_nz : UA47 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.

Definition c0_44 : Z := 7132829204912374043126321806578366234363936325537898577241029287785503305098183688593539757476070096356838175609325773565773591532426700309103479411998007425281749467342371921037058083625105375307998058482803945452267520.
Definition c0_45 : Z := 5192169888860892963009157137808913359275498082633194855531396565085513067067613150995729052127403079807949411551461905578569713389815305204492444112591244774074806649014200356922346629218802218602105507519397181227192499896320.
Definition c0_46 : Z := 3320162700739407859814128308625804612134665993235486733683841908408306681306259533363321231428084069153773549504373400800508335997481938923869321513019265699487562352588386691055830610194072834305047192120573943432198931607160432640.
Definition c0_47 : Z := 578837255162357712089673262410925103374716571963391469390170052342536015012680139468080834675948253126373509745758953183177338023414060092785012806362375970301114196075590986177488997073755241131486061142870492914728604096617457469440.

Example m0_44_lit : 120 * UA44 + 376 * UB44 = c0_44.
Proof. vm_compute. reflexivity. Qed.

Example m0_45_lit : 120 * UA45 + 376 * UB45 = c0_45.
Proof. vm_compute. reflexivity. Qed.

Example m0_46_lit : 120 * UA46 + 376 * UB46 = c0_46.
Proof. vm_compute. reflexivity. Qed.

Example m0_47_lit : 120 * UA47 + 376 * UB47 = c0_47.
Proof. vm_compute. reflexivity. Qed.

Example M_44_0 : M UA44 UB44 0 = c0_44.
Proof. vm_compute. reflexivity. Qed.
Example M_45_0 : M UA45 UB45 0 = c0_45.
Proof. vm_compute. reflexivity. Qed.
Example M_46_0 : M UA46 UB46 0 = c0_46.
Proof. vm_compute. reflexivity. Qed.
Example M_47_0 : M UA47 UB47 0 = c0_47.
Proof. vm_compute. reflexivity. Qed.

(* the per-anchor Cauchy bound computations: floor 3 at every anchor *)
(* (cross-check CHECK4/CB parity), each with its nonzero remainder face *)
(* so the floor is documented, not assumed *)
Example cb_44 : cnum UA44 UB44 / cden UA44 = 3%Z.
Proof. vm_compute. reflexivity. Qed.
Example cb_44_rem : cnum UA44 UB44 mod cden UA44
                   = 55668938241369772261353284149693632670720574758425966089272728814762893289852343878908352125220413596080267253337531490187879892856313501059998377812095404130771728548288028514152471311437044454582646068188746500137331904512%Z.
Proof. vm_compute. reflexivity. Qed.

Example cb_45 : cnum UA45 UB45 / cden UA45 = 3%Z.
Proof. vm_compute. reflexivity. Qed.
Example cb_45_rem : cnum UA45 UB45 mod cden UA45
                   = 40522852374291171368872115706299213700413431924347982007389387592557866234576365436506967737465147157767152343182940963244672219456763900298149921177646071494632683969216340041064344290985587838165104467262401931844753764025761792%Z.
Proof. vm_compute. reflexivity. Qed.

Example cb_46 : cnum UA46 UB46 / cden UA46 = 3%Z.
Proof. vm_compute. reflexivity. Qed.
Example cb_46_rem : cnum UA46 UB46 mod cden UA46
                   = 25912569476845082953066468352363123291168094589003735705776113457746862601016223942785587614283411382054230196221215098025302234928395741242927060028570804700142767550770910060344796405445614553269903531585711313986216196507245559107584%Z.
Proof. vm_compute. reflexivity. Qed.

Example cb_47 : cnum UA47 UB47 / cden UA47 = 3%Z.
Proof. vm_compute. reflexivity. Qed.
Example cb_47_rem : cnum UA47 UB47 mod cden UA47
                   = 4517598064348036876375223122042256568840550786116819376744918883809334301219132731462262038790047465198592912995707086665020273395647385416828289548409150679294666428220623043092574127015123758242009471829840912612585997419086767893745664%Z.
Proof. vm_compute. reflexivity. Qed.

(* the shared sweep geometry: 7 points over [-3,3] (kwin3_a :567 *)
(* shape) *)
Example sweep_len_kwin4 : length (zseq (-3) 7) = 7%nat.
Proof. reflexivity. Qed.

(* the per-anchor sweep blocks: 7 points, zero-free (cross check *)
(* CHECK5/SWEEP parity; kwin3_a :572-579 shape) *)
Example sweepb_44_true : sweepb_gen UA44 UB44 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.
Example sweepb_45_true : sweepb_gen UA45 UB45 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.
Example sweepb_46_true : sweepb_gen UA46 UB46 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.
Example sweepb_47_true : sweepb_gen UA47 UB47 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.

(* ============================== *)
(* Section D. The per-anchor release theorems (the mechanical           *)
(* per-anchor re-enumeration of the kwin3_a Section D proof road).      *)
(* [unconditional]                                                      *)
(* ============================== *)

Theorem M_44_nz : forall n : Z, M UA44 UB44 n <> 0.
(* [unconditional] the row-44 release: first cast (rows 41..50 *)
(* are the dispatcher window opened by the the earlier delivery work  *)
(* order after the earlier delivery closed 7..40; rows 44..47 leave that window  *)
(* with this cast). *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA44 UB44 n ua44_nz Hz) as Hcb.
  rewrite cb_44 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA44 UB44 (-3) 7 n sweepb_44_true Hin Hz).
Qed.

Theorem M_45_nz : forall n : Z, M UA45 UB45 n <> 0.
(* [unconditional] the row-45 release: first cast (rows 41..50 *)
(* are the dispatcher window opened by the the earlier delivery work  *)
(* order after the earlier delivery closed 7..40; rows 44..47 leave that window  *)
(* with this cast). *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA45 UB45 n ua45_nz Hz) as Hcb.
  rewrite cb_45 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA45 UB45 (-3) 7 n sweepb_45_true Hin Hz).
Qed.

Theorem M_46_nz : forall n : Z, M UA46 UB46 n <> 0.
(* [unconditional] the row-46 release: first cast (rows 41..50 *)
(* are the dispatcher window opened by the the earlier delivery work  *)
(* order after the earlier delivery closed 7..40; rows 44..47 leave that window  *)
(* with this cast). *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA46 UB46 n ua46_nz Hz) as Hcb.
  rewrite cb_46 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA46 UB46 (-3) 7 n sweepb_46_true Hin Hz).
Qed.

Theorem M_47_nz : forall n : Z, M UA47 UB47 n <> 0.
(* [unconditional] the row-47 release: first cast (rows 41..50 *)
(* are the dispatcher window opened by the the earlier delivery work  *)
(* order after the earlier delivery closed 7..40; rows 44..47 leave that window  *)
(* with this cast). *)
Proof.
  intros n Hz.
  pose proof (cauchy_bound UA47 UB47 n ua47_nz Hz) as Hcb.
  rewrite cb_47 in Hcb.
  assert (Hin : In n (zseq (-3) 7)).
  { assert (Ez : Z.of_nat 7 = 7) by (vm_compute; reflexivity).
    destruct (proj1 (Z.abs_le n 3) Hcb) as [Hlo Hhi].
    apply (zseq_In 7 (-3) n); [ lia | rewrite Ez; lia ]. }
  exact (sweepb_gen_sound UA47 UB47 (-3) 7 n sweepb_47_true Hin Hz).
Qed.

Lemma root_div_44 : forall r : Z, M UA44 UB44 r = 0 -> (r | c0_44).
(* [unconditional] root_divides instantiation; residual face only *)
Proof. intros r H. exact (root_divides UA44 UB44 r H). Qed.

Lemma root_div_45 : forall r : Z, M UA45 UB45 r = 0 -> (r | c0_45).
(* [unconditional] root_divides instantiation; residual face only *)
Proof. intros r H. exact (root_divides UA45 UB45 r H). Qed.

Lemma root_div_46 : forall r : Z, M UA46 UB46 r = 0 -> (r | c0_46).
(* [unconditional] root_divides instantiation; residual face only *)
Proof. intros r H. exact (root_divides UA46 UB46 r H). Qed.

Lemma root_div_47 : forall r : Z, M UA47 UB47 r = 0 -> (r | c0_47).
(* [unconditional] root_divides instantiation; residual face only *)
Proof. intros r H. exact (root_divides UA47 UB47 r H). Qed.

(* the carrier-face generators (kwin3_a :657-680 verbatim shapes) *)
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

Corollary linform_44_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA44 UB44 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA44 UB44 M_44_nz). Qed.

Corollary linform_44_nz_z : forall n : Z, n <> 0 -> linformR UA44 UB44 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA44 UB44 M_44_nz). Qed.

Corollary linform_45_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA45 UB45 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA45 UB45 M_45_nz). Qed.

Corollary linform_45_nz_z : forall n : Z, n <> 0 -> linformR UA45 UB45 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA45 UB45 M_45_nz). Qed.

Corollary linform_46_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA46 UB46 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA46 UB46 M_46_nz). Qed.

Corollary linform_46_nz_z : forall n : Z, n <> 0 -> linformR UA46 UB46 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA46 UB46 M_46_nz). Qed.

Corollary linform_47_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA47 UB47 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA47 UB47 M_47_nz). Qed.

Corollary linform_47_nz_z : forall n : Z, n <> 0 -> linformR UA47 UB47 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA47 UB47 M_47_nz). Qed.

(* ============================== *)
(* Section E. The cross-anchor window theorem: through the window table *)
(* face, the carrier face linformR (ftA n) (ftB n) (Z.of_nat n) is      *)
(* nonzero for every window row n in [44, 47].  Honest scope: rows      *)
(* 41..43 and 48..50 are the sibling modules' slices (kwin4_a / kwin4_c); *)
(* rows 1..40 ride their own records (the earlier windows); the rt-2 global-   *)
(* shape negative STANDS for any global polynomial shape; the limb-2    *)
(* body stays conjecture-layer; clear is not regular.                   *)
(* [unconditional]                                                      *)
(* ============================== *)

Lemma window_row_44 : linformR (ftA 44%nat) (ftB 44%nat) (Z.of_nat 44%nat) <> 0.
(* [unconditional] *)
Proof.
  change (ftA 44%nat) with UA44. change (ftB 44%nat) with UB44.
  apply linform_44_nz_nat. lia.
Qed.

Lemma window_row_45 : linformR (ftA 45%nat) (ftB 45%nat) (Z.of_nat 45%nat) <> 0.
(* [unconditional] *)
Proof.
  change (ftA 45%nat) with UA45. change (ftB 45%nat) with UB45.
  apply linform_45_nz_nat. lia.
Qed.

Lemma window_row_46 : linformR (ftA 46%nat) (ftB 46%nat) (Z.of_nat 46%nat) <> 0.
(* [unconditional] *)
Proof.
  change (ftA 46%nat) with UA46. change (ftB 46%nat) with UB46.
  apply linform_46_nz_nat. lia.
Qed.

Lemma window_row_47 : linformR (ftA 47%nat) (ftB 47%nat) (Z.of_nat 47%nat) <> 0.
(* [unconditional] *)
Proof.
  change (ftA 47%nat) with UA47. change (ftB 47%nat) with UB47.
  apply linform_47_nz_nat. lia.
Qed.

Theorem window4_linform_nz : forall n : nat,
  (44 <= n)%nat -> (n <= 47)%nat ->
  linformR (ftA n) (ftB n) (Z.of_nat n) <> 0.
(* [unconditional] the cross-anchor window theorem for the fourth     *)
(* window: the whole block [44, 47] through the table face (the      *)
(* kwin3_a :755-775 shape).  Honest scope: rows 41..43 and 48..50    *)
(* are the sibling modules' slices; rows 1..40 ride their own          *)
(* records; the rt-2 negative stands; the limb-2 body stays         *)
(* conjecture-layer; clear is not regular.                           *)
Proof.
  intros n Hlo Hhi.
  destruct (Nat.eq_dec n 44) as [E44 | NE44].
  { subst n. exact window_row_44. }
  destruct (Nat.eq_dec n 45) as [E45 | NE45].
  { subst n. exact window_row_45. }
  destruct (Nat.eq_dec n 46) as [E46 | NE46].
  { subst n. exact window_row_46. }
  destruct (Nat.eq_dec n 47) as [E47 | NE47].
  { subst n. exact window_row_47. }
  exfalso. lia.
Qed.

(* ============================== *)
(* Section F. In-piece negative controls (each command must fail; the   *)
(* compile stays rc 0 because Fail catches the failure). External cross-check        *)
(* controls: NC1 toy-root detector, NC2 narrow-bound traps, NC3         *)
(* transcription guard, NC4 window-cap honesty pair, NC5 bridge trap,   *)
(* NC6 magnitude trap (cross-check, nc_fired = 8).               *)
(* ============================== *)

(* NCA1: the row-44 constant term is c0_44, not zero *)
Fail Check (eq_refl : Z.eqb (M UA44 UB44 0) 0 = true).

(* NCA2: the row-47 constant term is c0_47, not zero (window bracket) *)
Fail Check (eq_refl : Z.eqb (M UA47 UB47 0) 0 = true).

(* NCA3: the row-44 Cauchy bound is 3, not 2 (a too-narrow domain claim) *)
Fail Check (eq_refl : (cnum UA44 UB44 / cden UA44) = 2%Z).

(* NCA4: the row-47 Cauchy bound is 3, not 2 (window bracket) *)
Fail Check (eq_refl : (cnum UA47 UB47 / cden UA47) = 2%Z).

(* NCA5: 3 sits inside the sweep and is not a row-45 root *)
Fail Check (eq_refl : Z.eqb (M UA45 UB45 3) 0 = true).

(* NCA6: window-cap honesty: claiming the window table holds a      *)
(* nonzero row 48 must fail (rows 48..50 are the dispatcher window  *)
(* of the sibling module kwin4_c; this is the in-file mirror of       *)
(* cross-check NC4/NC8) *)
Fail Check (eq_refl : Z.eqb (ftA 48%nat) 0 = false).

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
Print Assumptions M_44_nz.
Print Assumptions M_45_nz.
Print Assumptions M_46_nz.
Print Assumptions M_47_nz.
Print Assumptions root_div_44.
Print Assumptions root_div_45.
Print Assumptions root_div_46.
Print Assumptions root_div_47.
Print Assumptions linform_44_nz_nat.
Print Assumptions linform_44_nz_z.
Print Assumptions linform_45_nz_nat.
Print Assumptions linform_45_nz_z.
Print Assumptions linform_46_nz_nat.
Print Assumptions linform_46_nz_z.
Print Assumptions linform_47_nz_nat.
Print Assumptions linform_47_nz_z.
Print Assumptions window4_linform_nz.
