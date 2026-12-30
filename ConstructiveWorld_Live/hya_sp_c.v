(* Mission. hya_sp_c: W3 cleaned certification unit (wave-red32-040, W3
   window, SP-6..SP-7 group); statements are proven by constructive tactics
   (vm_compute / reflexivity) with Qed closure. Second face (in-body
   account): U1 counterexample form (the naive family identity between the
   (A,B)-pair face and the M face fails with the machine witness 404712 vs
   424869120, cast as in-Coq disequality theorems u1_naive_identity_fails_a/b)
   and U7 release form (frozen-table ROW 7 extension, M_7_nz unconditional);
   the rt-2 global-shape negative STANDS untouched; rows 8..40 stay open;
   the limb-2 body stays open-question-layer. E-a anchor: clear is not
   regular; no normality, distribution, or rate claim anywhere; the
   Bailey-Crandall main wall stands.
   Dependencies. Lia, List, ZArith (Stdlib only, no LIVE Require).
   Constructivity. No classical assumption entries; PA closure verified by
   coqchk (assumption census: none); labels: every Lemma/Theorem/Corollary
   below is [unconditional]; negative controls: four in-file Fail Check
   faces plus the four battery controls.
   Build. coqc 9.3.0 (vo magic 60bc), single-root sandbox topo compile,
   thermal-wrapped; .vo lands beside this source.
   References. W3 cleaned package [batch]; receipts in cert.json /
   VERDICT-W3-[batch].md; provenance (paths-not-contents):
   SHARED-BRIEF-PI-NORM.md (md5 1108b0d6e4675a74efda13dc1c24270d
   byte-identical); wave-red32-032/verdict.md s4.3/s4.4; wave-red32-017/
   verdict.md s4.2; wave-red32-010/hya_limb2_nonzero.v:100-166;
   s1/hya_limb2_bridge.v pins; battery battery_sp_c.py: 3 runs byte-identical
   stdout md5 979449ce0ffeabef74ebfacf3a3deac5, stderr empty, nc_fired=4;
   SP-6..SP-7 discipline: no nia, mul_le_mono ladders only, SELF-CONTAINED
   so the four-proof rides a full-closure coqchk with no escape channel
   needed. *)


















































From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.

Open Scope Z_scope.

(* ============================== *)
(* Section A. The kernel quartic family and the Cauchy engine (verbatim *)
(* copies from wave-red32-032/s3/hya_limb2_root.v; line anchors given). *)
(* ============================== *)

Definition D1 (j : Z) : Z := 8 * j + 1.            (* s3 :110 *)
Definition D4 (j : Z) : Z := 8 * j + 4.            (* s3 :111 *)
Definition D5 (j : Z) : Z := 8 * j + 5.            (* s3 :112 *)
Definition D6 (j : Z) : Z := 8 * j + 6.            (* s3 :113 *)

(* the odd part of the BBP block denominator (s3 :117) *)
Definition D_odd (j : Z) : Z := D1 j * (2 * j + 1) * D5 j * (4 * j + 3).

(* the block numerator with BBP weights (4, -2, -1, -1) (s3 :123-125) *)
Definition p_bbp (j : Z) : Z :=
  4 * D4 j * D5 j * D6 j - 2 * D1 j * D5 j * D6 j
  - D1 j * D4 j * D6 j - D1 j * D4 j * D5 j.

(* the kernel quartic: A-channel plus B-channel (s3 :128) *)
Definition M (a b n : Z) : Z := 8 * a * D_odd n + b * p_bbp n.

(* canonical family spots (s3 :131-140) *)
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

(* [unconditional] the explicit quartic expansion (s3 :144-150 verbatim) *)
Theorem M_expand : forall a b n : Z,
  M a b n = 4096 * a * (n * n * n * n)
          + 8192 * a * (n * n * n)
          + (5696 * a + 960 * b) * (n * n)
          + (1552 * a + 1208 * b) * n
          + (120 * a + 376 * b).
Proof. intros a b n. unfold M, D_odd, p_bbp, D1, D4, D5, D6. ring. Qed.

(* the W face: the quartic splits as M a b r = r * W a b r + c0 (s3 :161) *)
Definition W (a b r : Z) : Z :=
  4096 * a * (r * r * r) + 8192 * a * (r * r)
  + (5696 * a + 960 * b) * r + (1552 * a + 1208 * b).

Lemma M_split : forall a b r : Z,
  M a b r = r * W a b r + (120 * a + 376 * b).
(* [unconditional] s3 :165-168 verbatim *)
Proof. intros a b r. unfold M, W, D_odd, p_bbp, D1, D4, D5, D6. ring. Qed.

Theorem root_divides : forall a b r : Z,
  M a b r = 0 -> (r | (120 * a + 376 * b)).
(* [unconditional] s3 :170-179 verbatim; the per-pin residual carrier *)
Proof.
  intros a b r H. rewrite M_split in H.
  exists (- W a b r)%Z.
  replace ((- W a b r) * r) with (-(W a b r * r)) by ring.
  lia.
Qed.

Lemma abs_ge1 : forall k : Z, k <> 0 -> 1 <= Z.abs k.
(* [unconditional] s3 :181-185 verbatim *)
Proof.
  intros k Hk. destruct (Z.abs_spec k) as [[H1 H2] | [H1 H2]]; lia.
Qed.

(* SP-6 discipline: the deterministic monotonicity ladders (s3 :203-244  *)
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

(* the Cauchy numerator/denominator (s3 :254-258 verbatim) *)
Definition cnum (a b : Z) : Z :=
  8192 * Z.abs a + Z.abs (5696 * a + 960 * b)
  + Z.abs (1552 * a + 1208 * b) + Z.abs (120 * a + 376 * b).

Definition cden (a : Z) : Z := 4096 * Z.abs a.

Lemma cnum_nonneg : forall a b : Z, 0 <= cnum a b.
(* [unconditional] s3 :260-262 verbatim *)
Proof. intros a b. unfold cnum. lia. Qed.

Lemma cden_pos : forall a : Z, a <> 0 -> 0 < cden a.
(* [unconditional] s3 :264-275 verbatim *)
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
(* [unconditional] s3 :277-401 verbatim (the triangle chain; the N      *)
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
(* [unconditional] s3 :403-423 verbatim *)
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
(* [unconditional] s3 :425-437 verbatim (Z.div floor; the integer sweep *)
(* domain is [-floor, floor]).                                         *)
Proof.
  intros a b r Ha Hm.
  pose proof (cauchy_mul a b r Ha Hm) as H.
  apply Z.div_le_lower_bound.
  - apply cden_pos. exact Ha.
  - replace (cden a * Z.abs r) with (Z.abs r * cden a) by ring.
    exact H.
Qed.

(* the scan-domain machinery (s3 :443-473 verbatim) *)
Fixpoint zseq (lo : Z) (cnt : nat) : list Z :=
  match cnt with
  | O => nil
  | S c' => lo :: zseq (lo + 1) c'
  end.

Lemma zseq_In : forall cnt : nat, forall lo c : Z,
  lo <= c -> c <= lo + Z.of_nat cnt - 1 -> In c (zseq lo cnt).
(* [unconditional] s3 :449-458 verbatim *)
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
(* [unconditional] s3 :465-473 verbatim *)
Proof.
  intros a b lo cnt c Hs Hin.
  pose proof (proj1 (forallb_forall _ _) Hs) as Hall.
  specialize (Hall c Hin). cbv beta in Hall.
  intro Hz. rewrite Hz in Hall. simpl in Hall. discriminate Hall.
Qed.

(* ============================== *)
(* Section B. U1 COUNTEREXAMPLE FORM: the naive family identity between *)
(* the (A,B)-pair face and the M face, refuted at both Euler channels   *)
(* as positive in-Coq disequality theorems (s1 NC2 :372-375 upgraded    *)
(* from Fail Check to statement-level certificate). [unconditional]     *)
(* Honest scope: witness-level confirmation of the calib T3 verdict row *)
(* only; the family-level no-map judgment is NOT re-adjudicated here;   *)
(* the T5 clearing identity is the correct rational-value translation;  *)
(* the Z-level Qnum identity stays open (U2).                           *)
(* ============================== *)

(* the campaign linform face (wave-red32-010 :100-101 verbatim shape) *)
Definition lfsf (A B : nat -> Z) (p : Z) (q n : nat) : Z :=
  A n * Z.of_nat q + B n * p.

(* the pinned-row carrier face (s3 :893-894 linformR verbatim) *)
Definition linformR (a b n : Z) : Z :=
  a * n * (8 * D_odd n) + b * n * p_bbp n.

Lemma linformR_eq : forall a b n : Z, linformR a b n = n * M a b n.
(* [unconditional] s3 :896-898 verbatim *)
Proof. intros a b n. unfold linformR, M. ring. Qed.

(* the born-window pin row 1 (s1 :171-172; wave-red32-010 :112/:160) *)
Definition UA1 : Z := 22544.
Definition UB1 : Z := (-7176)%Z.

(* the r/s-family face values at the two Euler channels, n = 1 *)
Example u1_rs_val_19_24 :
  lfsf (fun _ => UA1) (fun _ => UB1) 19 24 1 = 404712%Z.
(* [unconditional] s1 :182 pin_cross_linform parity *)
Proof. vm_compute. reflexivity. Qed.

Example u1_rs_val_160_204 :
  lfsf (fun _ => UA1) (fun _ => UB1) 160 204 1 = 3450816%Z.
(* [unconditional] second Euler channel (battery CHECK0 cross) *)
Proof. vm_compute. reflexivity. Qed.

(* the M-family face value at n = 1 (the pinned-row carrier dress) *)
Example u1_m_val_1 : linformR UA1 UB1 1 = 424869120%Z.
(* [unconditional] the M face at the born pin (battery CHECK0) *)
Proof. vm_compute. reflexivity. Qed.

Theorem u1_naive_identity_fails_a :
  lfsf (fun _ => UA1) (fun _ => UB1) 19 24 1 <> linformR UA1 UB1 1.
(* [unconditional] the U1 machine witness, channel (19,24): 404712 vs   *)
(* 424869120; positive disequality (s1 Fail Check NC2 :372 upgraded).  *)
Proof.
  intro Heq. vm_compute in Heq. discriminate Heq.
Qed.

Theorem u1_naive_identity_fails_b :
  lfsf (fun _ => UA1) (fun _ => UB1) 160 204 1 <> linformR UA1 UB1 1.
(* [unconditional] the second Euler channel (160,204): 3450816 vs       *)
(* 424869120; the naive identity fails on both channels.               *)
Proof.
  intro Heq. vm_compute in Heq. discriminate Heq.
Qed.

(* ============================== *)
(* Section C. U7 RELEASE FORM: the per-row quartic-channel road extended *)
(* to frozen-table row 7 (the road that survives the rt-2 global-shape  *)
(* negative, since it claims no global polynomial). The pin literals    *)
(* are the wave-red32-010 frozen-table row 7 bytes; the Cauchy bound    *)
(* reads 3 and the 7-point sweep is zero-free, so the nz theorem is     *)
(* unconditional. [unconditional]                                       *)
(* Honest scope: rows 8..40 stay open (per-anchor seat dispatch,        *)
(* wave-red32-032 verdict 4.6-3, dispatcher window); the rt-2 negative  *)
(* STANDS for any global polynomial shape; the limb-2 body stays        *)
(* open-question-layer (calib T5); clear is not regular.                   *)
(* ============================== *)

(* frozen-table row 7 (wave-red32-010 :118 tA 7 / :166 tB 7, byte-      *)
(* identical to planb3_g1_calib.v rows; battery CHECK1 re-extraction)   *)
Definition UA7 : Z := 1347172462953838057496096076267520.
Definition UB7 : Z := (-428818313352773146987517929596000)%Z.

(* the frozen calibration table, rows 1..7 excerpt (wave-red32-010      *)
(* :112-118 and :160-166 verbatim; default 0 outside, as in the canon)  *)
Definition ftA (k : nat) : Z :=
  match k with
  | 1%nat => 22544%Z
  | 2%nat => 3078046528%Z
  | 3%nat => 454517862426880%Z
  | 4%nat => 3999790894987706368%Z
  | 5%nat => 44230049385590737731772416%Z
  | 6%nat => 230743449614622617907786072064%Z
  | 7%nat => 1347172462953838057496096076267520%Z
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
  | _ => 0%Z
  end.

(* the row-7 bite: the pin IS frozen-table row 7 *)
Example cross_tA_7 : ftA 7%nat = UA7.
Proof. reflexivity. Qed.
Example cross_tB_7 : ftB 7%nat = UB7.
Proof. reflexivity. Qed.

(* pin nonzero (needed by the Cauchy bound; s3 :595-606 shape) *)
Example ua7_nz : UA7 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.

(* the constant-term face c0_7 = 120*UA7 + 376*UB7 (battery CHECK4;     *)
(* SP-3 downgrade: no divisor list is cast, the sweep carries           *)
(* statement-level completeness)                                        *)
Definition c0_7 : Z := 425009733817863632224787624006400.

Example m0_7_lit : 120 * UA7 + 376 * UB7 = c0_7.
Proof. vm_compute. reflexivity. Qed.

Example M_7_0 : M UA7 UB7 0 = c0_7.
Proof. vm_compute. reflexivity. Qed.

(* the Cauchy bound at row 7 evaluates to 3 (battery CHECK2 parity:     *)
(* floor 3 with nonzero remainder; the SAME [-3,3] scan domain as the   *)
(* six s3 pins)                                                         *)
Example cb_7 : cnum UA7 UB7 / cden UA7 = 3%Z.
Proof. vm_compute. reflexivity. Qed.

Example sweep_len_7 : length (zseq (-3) 7) = 7%nat.
Proof. reflexivity. Qed.

(* the row-7 sweep battery: 7 points, zero-free (battery CHECK3 parity) *)
Example sweepb_7_true : sweepb_gen UA7 UB7 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.

(* ============================== *)
(* Section D. The row-7 release theorems (s3 Section E shape verbatim;  *)
(* the mechanical per-pin re-enumeration).                              *)
(* ============================== *)

Theorem M_7_nz : forall n : Z, M UA7 UB7 n <> 0.
(* [unconditional] the U7 release: any integer root satisfies the       *)
(* Cauchy bound 3, hence sits in the 7-point sweep, hence is excluded   *)
(* by the battery. Proof shape = s3 M_1_nz..M_6_nz (:685-760).          *)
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

(* the per-pin integer-root residual face (SP-3 downgrade carrier) *)
Lemma root_div_7 : forall r : Z, M UA7 UB7 r = 0 -> (r | c0_7).
(* [unconditional] root_divides instantiation; residual face only *)
Proof. intros r H. exact (root_divides UA7 UB7 r H). Qed.

(* the carrier-face generators (s3 :900-923 verbatim shapes) *)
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

Corollary linform_7_nz_nat : forall n : nat, (1 <= n)%nat ->
  linformR UA7 UB7 (Z.of_nat n) <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_nat_gen UA7 UB7 M_7_nz). Qed.

Corollary linform_7_nz_z : forall n : Z, n <> 0 -> linformR UA7 UB7 n <> 0.
(* [unconditional] *)
Proof. exact (linformR_nz_z_gen UA7 UB7 M_7_nz). Qed.

(* ============================== *)
(* Section E. In-piece negative controls (each command must fail; the   *)
(* compile stays rc 0 because Fail catches the failure). Battery        *)
(* controls: NC1 toy-root detector, NC2 narrow-bound trap, NC3          *)
(* transcription guard, NC4 identity refuted (battery_sp_c.py,          *)
(* nc_fired=4).                                                         *)
(* ============================== *)

(* NC1: the row-7 constant term is c0_7, not zero *)
Fail Check (eq_refl : Z.eqb (M UA7 UB7 0) 0 = true).

(* NC2: the row-7 Cauchy bound is 3, not 2 (a too-narrow domain claim)  *)
Fail Check (eq_refl : (cnum UA7 UB7 / cden UA7) = 2%Z).

(* NC3: 3 sits inside the sweep and is not a root *)
Fail Check (eq_refl : Z.eqb (M UA7 UB7 3) 0 = true).

(* NC4: the U1 naive family identity must fail (the eq_refl conversion  *)
(* cannot be built; this is the s1 :372 NC2 shape re-cast)              *)
Fail Check (eq_refl : lfsf (fun _ => UA1) (fun _ => UB1) 19 24 1
                     = linformR UA1 UB1 1).

(* ============================== *)
(* Section F. Four-proof face: assumptions printed for every load-      *)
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
Print Assumptions u1_naive_identity_fails_a.
Print Assumptions u1_naive_identity_fails_b.
Print Assumptions M_7_nz.
Print Assumptions root_div_7.
Print Assumptions linform_7_nz_nat.
Print Assumptions linform_7_nz_z.
