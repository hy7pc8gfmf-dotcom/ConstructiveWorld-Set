(* ======================================================================== *)
(* hya_nt19_translate.v - ATG-2 translation face, worktrack zhengpeng-2.    *)
(* Cleaned under batch SETCI-RSI-W12RESUP-001; statement faces frozen.      *)
(* Mission.        Sawin rank bound to |mean| decay, translation face:      *)
(*                 discrete Cauchy-Schwarz row-sum bound (variance          *)
(*                 identity route), deep-congruence pinning, row-sum        *)
(*                 congruence lifting, exact mean transfer in the pinned    *)
(*                 tier, tier classification with explicit Z criteria,      *)
(*                 the census backtest interface, and consumption bridges   *)
(*                 of the ATG-1 certified leaf (sawin_rank_lower,           *)
(*                 det_abs_bound_square).  Proven core = MO 519908 head     *)
(*                 answer via the ATG-1 leaf; claim-layer content enters    *)
(*                 no proof; the 519/2000 exact-zero census is consumed     *)
(*                 through the injection-point interface only (zero         *)
(*                 re-run, zero fabrication).                               *)
(* Dependencies.   Stdlib ZArith, List, Lia + atg_sawin_lemma.              *)
(* Constructivity. Pure Set; no Coq.Reals, no classical logic; bounds in    *)
(*                 Z/N; comparators Z.leb/Z.ltb family.  The                *)
(*                 phase-coordinate carrier (G-ATG2-1) is not yet in the    *)
(*                 tree, so congruence and rank inputs ride explicit        *)
(*                 Section premises tagged CONDITIONAL; no pre-claiming.    *)
(* Build.          coqc -q hya_nt19_translate.v (ATG-1 leaf on load path).  *)
(* References.     the PI-NORM shared brief (md5                           *)
(*                 1108b0d6e4675a74efda13dc1c24270d); atg002/cast.md;      *)
(*                 atg001 cert-volume.md; the ATG guide 本卷版记 section        *)
(*                 5.2 steps 5 and 6; write domain atg002/atk-2 only,       *)
(*                 zero push.                                               *)
(* ======================================================================== *)

From Stdlib Require Import ZArith List Lia.
Require Import atg_sawin_lemma.
Import ListNotations.
Open Scope Z_scope.

(* ================================================================== *)
(* Annotation ledger (read first).                                    *)
(*   [unconditional]      : closed theorem, no carrier premise.       *)
(*   [proven-implication] : the implication is unconditionally proven;*)
(*                          its data premises (entry caps, congruence, *)
(*                          rank input) are constructor duty for the    *)
(*                          live orbit face (G-ATG2-1, not yet in the tree).   *)
(*   [CONDITIONAL-carrier]: rides the phase-coordinate carrier        *)
(*                          premises via Section Premise; instance  *)
(*                          truth is open until G-ATG2-1 lands.       *)
(* The log-face comparison (log tier vs substantive decay) is not      *)
(* castable in pure Z: it stays a documentation face, per the ATG-1    *)
(* leaf section G precedent. The machine criterion is the explicit     *)
(* pinning threshold in classify_tier plus the explicit target         *)
(* comparison in k_bound_ok / pinned_meets_target.                     *)
(* ================================================================== *)

(* Translation-loss ledger (explicit, per work item).                *)
(*   L1 pinned tier : mean numerator transfers exactly from the       *)
(*     uniform reference (zero transfer loss); all loss lives on the  *)
(*     premise side (the carrier construction G-ATG2-1).              *)
(*   L2 subpin tier : only the triangle cap |mean_num| <= T^2 * xA    *)
(*     survives (loss factor T^2 explicit); no decay is certified,    *)
(*     this is the honest downgrade face (falsification signature     *)
(*     applies, verdict belongs to the adjudication track).                 *)
(*   L3 rank face   : the Sawin rank floor is assembled (bridge +     *)
(*     Hadamard cap with factorial loss fact r * x^r) but does not    *)
(*     enter the pinned-tier transfer; the rank-to-incoherence glue   *)
(*     remains the open ATG-2 workload and is NOT pre-claimed.        *)
(*   L4 exact-zero  : census members (519/2000 face, z1/ZT-20B/ZB20f/  *)
(*     ZT-21 volumes) satisfy every nonnegative bound trivially; the   *)
(*     interface consumes the census via S : nat -> bool, zero re-run.*)
(* ================================================================== *)

(* ================================================================== *)
(* Section A. Z list sums and constants.                              *)
(* ================================================================== *)

Definition zsumsq (l : list Z) : Z :=
  fold_right (fun x acc => x * x + acc) 0 l.

Lemma zsum_cons : forall (x : Z) (t : list Z), zsum (x :: t) = x + zsum t.
Proof. intros. reflexivity. Qed.

Lemma zsumsq_cons : forall (x : Z) (t : list Z),
  zsumsq (x :: t) = x * x + zsumsq t.
Proof. intros. reflexivity. Qed.

Lemma zsum_app : forall l1 l2 : list Z, zsum (l1 ++ l2) = zsum l1 + zsum l2.
Proof.
  induction l1 as [|a t IH]; intros l2.
  - reflexivity.
  - cbn [app]. rewrite zsum_cons, IH, zsum_cons. lia.
Qed.

Lemma zsum_const_seq : forall (n : nat) (c : Z),
  zsum (map (fun _ => c) (seq 0 n)) = Z.of_nat n * c.
Proof.
  intros n c. revert n. induction n as [|n IH].
  - reflexivity.
  - rewrite seq_S, map_app, zsum_app.
    rewrite IH.
    replace (map (fun _ : nat => c) [(0 + n)%nat]) with [c]
      by reflexivity.
    replace (zsum [c]) with (c + 0) by reflexivity.
    lia.
Qed.

(* ================================================================== *)
(* Section B. [unconditional] discrete Cauchy-Schwarz special case    *)
(* (row-sum bound): (sum l)^2 <= |l| * sum of squares, proven by the  *)
(* variance identity route; zero Reals, zero floating point.          *)
(* ================================================================== *)

Lemma cs_list : forall l : list Z,
  zsum l * zsum l <= Z.of_nat (length l) * zsumsq l.
Proof.
  induction l as [|x t IH].
  - change (zsum (@nil Z)) with 0%Z.
    change (zsumsq (@nil Z)) with 0%Z.
    cbn [length]. change (Z.of_nat 0) with 0%Z.
    apply Z.le_refl.
  - destruct t as [|y t].
    + rewrite zsum_cons, zsumsq_cons.
      cbn [length]. change (Z.of_nat 1) with 1%Z.
      rewrite !Z.add_0_r, Z.mul_1_l.
      apply Z.le_refl.
    + rewrite zsum_cons, zsumsq_cons.
      assert (Hlen2 : (length (x :: y :: t) = S (length (y :: t)))%nat)
        by reflexivity.
      assert (Hlen1 : (length (y :: t) = S (length t))%nat)
        by reflexivity.
      rewrite Hlen2, Nat2Z.inj_succ.
      assert (Hn0 : 0 <= Z.of_nat (length (y :: t))) by apply Nat2Z.is_nonneg.
      assert (Hn1 : 1 <= Z.of_nat (length (y :: t))).
      { rewrite Hlen1, Nat2Z.inj_succ. lia. }
      remember (zsum (y :: t)) as S eqn:HS in *.
      remember (zsumsq (y :: t)) as Q eqn:HQ in *.
      set (n := Z.of_nat (length (y :: t))) in *.
      assert (Hs1 : Z.succ n = n + 1) by lia.
      rewrite Hs1 in *.
      assert (Hsq : 0 <= (S - n * x) * (S - n * x)).
      { destruct (Z_le_gt_dec 0 (S - n * x)) as [Hc | Hc].
        - apply (Z.mul_le_mono_nonneg 0%Z (S - n * x) 0%Z (S - n * x)); lia.
        - assert (HX : (S - n * x) * (S - n * x)
                       = (- (S - n * x)) * (- (S - n * x))) by ring.
          rewrite HX.
          replace (- (S - n * x)) with (n * x - S) by ring.
          apply (Z.mul_le_mono_nonneg 0%Z (n * x - S) 0%Z (n * x - S)); lia. }
      assert (Hid : n * (n * (x * x) + Q - 2 * x * S)
                    = (S - n * x) * (S - n * x) + (n * Q - S * S)) by ring.
      assert (HnE : 0 <= n * (n * (x * x) + Q - 2 * x * S))
        by (rewrite Hid; lia).
      assert (HE : 0 <= n * (x * x) + Q - 2 * x * S).
      { destruct (Z_le_gt_dec 0 (n * (x * x) + Q - 2 * x * S))
          as [Hpos | Hneg]; [exact Hpos |].
        assert (Hmul : n * (n * (x * x) + Q - 2 * x * S) <= n * (-1))
          by (apply (Z.mul_le_mono_nonneg_l
                       (n * (x * x) + Q - 2 * x * S) (-1) n); lia).
        lia. }
      assert (Hfin : (n + 1) * (x * x + Q) - (x + S) * (x + S)
                     = (n * Q - S * S) + (n * (x * x) + Q - 2 * x * S))
        by ring.
      lia.
Qed.

Lemma zsumsq_cap : forall (l : list Z) (x : Z),
  0 <= x -> (forall v, In v l -> Z.abs v <= x) ->
  zsumsq l <= Z.of_nat (length l) * (x * x).
Proof.
  induction l as [|v t IH]; intros x Hx Hb.
  - change (zsumsq (@nil Z)) with 0%Z.
    cbn [length]. change (Z.of_nat 0) with 0%Z.
    apply Z.le_refl.
  - rewrite zsumsq_cons. cbn [length]. rewrite Nat2Z.inj_succ.
    replace (Z.succ (Z.of_nat (length t)))
      with (Z.of_nat (length t) + 1) by lia.
    assert (Hv : Z.abs v <= x) by (apply Hb; left; reflexivity).
    assert (Ht : zsumsq t <= Z.of_nat (length t) * (x * x))
      by (apply IH; [exact Hx | intros w Hw; apply Hb; right; exact Hw]).
    assert (Hvv : v * v <= x * x).
    { destruct (Z_le_gt_dec 0 v) as [H0 | H0].
      - assert (Hveq : Z.abs v = v) by (apply Z.abs_eq; exact H0).
        apply (Z.mul_le_mono_nonneg v x v x); lia.
      - assert (Hw : 0 <= - v) by lia.
        assert (Hveq : Z.abs v = - v).
        { rewrite <- (Z.abs_opp v). apply Z.abs_eq. lia. }
        replace (v * v) with ((- v) * (- v)) by ring.
        apply (Z.mul_le_mono_nonneg (- v) x (- v) x); lia. }
    replace ((Z.of_nat (length t) + 1) * (x * x))
      with (Z.of_nat (length t) * (x * x) + x * x) by ring.
    lia.
Qed.

(* ================================================================== *)
(* Section C. [unconditional] deep-congruence pinning: congruence     *)
(* plus entry caps plus strict threshold force equality. This is the  *)
(* discrete heart of the Sawin mechanism on the Z face.               *)
(* ================================================================== *)

Lemma congr_pinned_eq : forall m a b cA cB : Z,
  zcongr m a b -> Z.abs a <= cA -> Z.abs b <= cB -> cA + cB < m -> a = b.
Proof.
  intros m a b cA cB [q Hq] HA HB Hlt.
  assert (Hm0 : 0 <= m) by lia.
  destruct (Z.eq_dec q 0) as [H0 | H0].
  - rewrite H0, Z.mul_0_r in Hq. lia.
  - exfalso.
    assert (Hq1 : 1 <= Z.abs q).
    { apply (proj2 (Z.abs_pos q)) in H0. lia. }
    assert (Hqa : 0 <= Z.abs q) by (apply Z.abs_nonneg).
    assert (Hqabs : m <= Z.abs (a - b)).
    { rewrite Hq, Z.abs_mul, (Z.abs_eq m Hm0).
      apply (Z.le_trans m (m * 1)); [lia |].
      apply (Z.mul_le_mono_nonneg m m 1 (Z.abs q)); lia. }
    assert (Hd : Z.abs (a - b) <= cA + cB).
    { replace (a - b) with (a + (- b)) by ring.
      rewrite Z.abs_triangle, Z.abs_opp. lia. }
    lia.
Qed.

(* ================================================================== *)
(* Section D. row-sum and mean-numerator face on the leaf matrix      *)
(* carrier (matrix / val_at / row_at / zsum all consumed from the     *)
(* ATG-1 certified leaf).                                             *)
(* ================================================================== *)

Definition rowsum (M : matrix) (i : nat) : Z := zsum (row_at M i).
Definition mean_num (M : matrix) : Z :=
  zsum (map (rowsum M) (seq 0 (length M))).

Lemma row_len_eq : forall (M : matrix) (i : nat),
  square_m M -> (i < length M)%nat -> length (row_at M i) = length M.
Proof.
  intros M i Hsq Hi.
  apply (proj1 (Forall_forall _ _) Hsq).
  apply (nth_In M (@nil Z)). exact Hi.
Qed.

(* [proven-implication] row-sum cap: |rowsum| <= T * x (loss factor T). *)
Lemma rowsum_abs_cap : forall (M : matrix) (x : Z) (i : nat),
  0 <= x -> square_m M -> (forall i j, Z.abs (val_at M i j) <= x) ->
  Z.abs (rowsum M i) <= Z.of_nat (length M) * x.
Proof.
  intros M x i Hx Hsq Hb. unfold rowsum.
  assert (HB : 0 <= Z.of_nat (length M) * x)
    by (apply (Z.mul_le_mono_nonneg 0%Z (Z.of_nat (length M)) 0%Z x); lia).
  assert (Hcap : forall v, In v (row_at M i) -> Z.abs v <= x).
  { intros v Hv.
    destruct (In_nth (row_at M i) v 0%Z Hv) as [j [Hj Hjv]].
    rewrite <- Hjv. exact (Hb i j). }
  apply Z.le_trans with (Z.of_nat (length (row_at M i)) * x).
  - apply zsum_abs_bound; [exact Hcap | exact Hx].
  - destruct (Nat.lt_ge_cases i (length M)) as [Hi | Hi].
    + rewrite (row_len_eq M i Hsq Hi). apply Z.le_refl.
    + unfold row_at. rewrite nth_overflow by exact Hi.
      cbn [length]. lia.
Qed.

(* [proven-implication] triangle mean cap: |mean_num| <= T^2 * xA     *)
(* (loss factors T * T explicit in the statement shape).              *)
Lemma mean_num_abs_cap : forall (M : matrix) (xA : Z),
  0 <= xA -> square_m M -> (forall i j, Z.abs (val_at M i j) <= xA) ->
  Z.abs (mean_num M) <= Z.of_nat (length M) * (Z.of_nat (length M) * xA).
Proof.
  intros M xA Hx Hsq Hb. unfold mean_num.
  assert (HB : 0 <= Z.of_nat (length M) * xA).
  { apply (Z.mul_le_mono_nonneg 0%Z (Z.of_nat (length M)) 0%Z xA); lia. }
  apply Z.le_trans with
    (Z.of_nat (length (map (rowsum M) (seq 0 (length M))))
       * (Z.of_nat (length M) * xA)).
  - apply (zsum_abs_bound (map (rowsum M) (seq 0 (length M)))
             (Z.of_nat (length M) * xA)).
    + intros w Hw. apply in_map_iff in Hw. destruct Hw as [i [Hiw Hin]].
      rewrite <- Hiw. apply (rowsum_abs_cap M xA i); assumption.
    + exact HB.
  - rewrite (length_map (rowsum M) (seq 0 (length M))), seq_length.
    apply Z.le_refl.
Qed.

(* [proven-implication] elementwise congruence lifts to row sums.     *)
Lemma rowsum_congr : forall m A B i,
  zcongr_mat m A B -> zcongr m (rowsum A i) (rowsum B i).
Proof.
  intros m A B i Hc. destruct Hc as [Hlen Hrows].
  unfold rowsum, row_at.
  destruct (Hrows i) as [Hrl Hpt].
  apply (zsum_congr m).
  - exact Hrl.
  - intros j. exact (Hpt j).
Qed.

(* [proven-implication] elementwise congruence lifts to the mean      *)
(* numerator (consumes leaf zsum_congr_map).                          *)
Lemma mean_num_congr : forall m A B,
  zcongr_mat m A B -> length A = length B ->
  zcongr m (mean_num A) (mean_num B).
Proof.
  intros m A B Hc Hlen. unfold mean_num. rewrite <- Hlen.
  apply (zsum_congr_map m).
  intros j Hj. apply (rowsum_congr m). exact Hc.
Qed.

(* [unconditional] uniform-reference face: all row sums equal s gives *)
(* the exact numerator T * s.                                         *)
Lemma mean_num_eq_const : forall (M : matrix) (s : Z),
  (forall i, (i < length M)%nat -> rowsum M i = s) ->
  mean_num M = Z.of_nat (length M) * s.
Proof.
  intros M s H. unfold mean_num.
  assert (Hmap : map (rowsum M) (seq 0 (length M))
                 = map (fun _ => s) (seq 0 (length M))).
  { apply map_ext_in. intros a Ha. apply in_seq in Ha. apply H. lia. }
  rewrite Hmap. apply zsum_const_seq.
Qed.

(* ================================================================== *)
(* Section E. ATG-1 certified-leaf consumption bridges.               *)
(* ================================================================== *)

(* [proven-implication] Sawin bridge: raw Sawin premises give the     *)
(* rank floor on the deviation matrix; the congruence premise is the  *)
(* not-yet-in-tree carrier face (G-ATG2-1), carried explicitly.       *)
Lemma sawin_bridge : forall (Adev Bref : matrix) (p qk x : Z) (r : nat),
  2 <= p -> 1 <= qk -> 0 <= x ->
  square_m Adev -> square_m Bref -> length Adev = length Bref ->
  zcongr_mat (p ^ qk) Adev Bref ->
  (forall i j, Z.abs (val_at Bref i j) <= x) ->
  rank_ge Bref r ->
  (fact r * x ^ Z.of_nat r <? p ^ qk) = true ->
  rank_ge Adev r.
Proof.
  intros Adev Bref p qk x r Hp Hq Hx HsA HsB Hl Hc Hb Hr Hcond.
  apply (sawin_rank_lower Adev Bref p qk x r); try assumption.
  lia.
Qed.

(* [proven-implication] Hadamard cap with the explicit factorial loss *)
(* coefficient fact r * x^r (consumes leaf det_abs_bound_square).     *)
Lemma hadamard_cap_minor :
  forall (M : matrix) (rs cs : list nat) (xA : Z) (r : nat),
  0 <= xA -> length rs = r -> length cs = r -> square_m M ->
  (forall i j, Z.abs (val_at M i j) <= xA) ->
  in_range_rows M rs -> in_range_cols M cs ->
  Z.abs (det (submatrix M rs cs)) <= fact r * xA ^ Z.of_nat r.
Proof.
  intros M rs cs xA r HxA Hlen HlenC Hsq Hb Hr Hc.
  apply (det_abs_bound_square r).
  - rewrite submatrix_length. exact Hlen.
  - apply submatrix_square. rewrite Hlen, HlenC. reflexivity.
  - exact HxA.
  - intros i j. apply (abs_val_at_submatrix_le xA M rs cs i j); assumption.
Qed.

(* ================================================================== *)
(* Section F. decay-tier classification, explicit Z criteria.         *)
(*   tier_pinned : the congruence depth beats the cap sum, so row     *)
(*     sums transfer exactly (substantive-transfer candidate).        *)
(*   tier_subpin : the assembly certifies only the trivial cap;       *)
(*     honest downgrade (falsification signature applies).            *)
(* The log-face comparison stays documentation (annotation ledger);   *)
(* the Z surrogate criterion is the comparison below, machine checked.*)
(* ================================================================== *)

Inductive tier : Set := tier_pinned | tier_subpin.

Definition classify_tier (p qk xA xB : Z) (Tn : nat) : tier :=
  if (Z.of_nat Tn * (xA + xB) <? p ^ qk)%Z then tier_pinned else tier_subpin.

(* [unconditional] the classification criterion is explicit and exact. *)
Lemma classify_pinned_fwd : forall p qk xA xB (Tn : nat),
  classify_tier p qk xA xB Tn = tier_pinned ->
  (Z.of_nat Tn * (xA + xB) < p ^ qk)%Z.
Proof.
  intros p qk xA xB Tn Hc. unfold classify_tier in Hc.
  destruct (Z.ltb_spec0 (Z.of_nat Tn * (xA + xB)) (p ^ qk)) as [Hlt | Hge].
  - exact Hlt.
  - exfalso. discriminate Hc.
Qed.

Lemma classify_pinned_bwd : forall p qk xA xB (Tn : nat),
  (Z.of_nat Tn * (xA + xB) < p ^ qk)%Z ->
  classify_tier p qk xA xB Tn = tier_pinned.
Proof.
  intros p qk xA xB Tn Hlt. unfold classify_tier.
  destruct (Z.ltb_spec0 (Z.of_nat Tn * (xA + xB)) (p ^ qk)) as [Hl | Hge].
  - reflexivity.
  - exfalso. apply Hge. exact Hlt.
Qed.

Lemma classify_subpin_fwd : forall p qk xA xB (Tn : nat),
  classify_tier p qk xA xB Tn = tier_subpin ->
  (p ^ qk <= Z.of_nat Tn * (xA + xB))%Z.
Proof.
  intros p qk xA xB Tn Hc. unfold classify_tier in Hc.
  destruct (Z.ltb_spec0 (Z.of_nat Tn * (xA + xB)) (p ^ qk)) as [Hlt | Hge].
  - discriminate Hc.
  - lia.
Qed.

Lemma classify_subpin_bwd : forall p qk xA xB (Tn : nat),
  (p ^ qk <= Z.of_nat Tn * (xA + xB))%Z ->
  classify_tier p qk xA xB Tn = tier_subpin.
Proof.
  intros p qk xA xB Tn Hle. unfold classify_tier.
  destruct (Z.ltb_spec0 (Z.of_nat Tn * (xA + xB)) (p ^ qk)) as [Hlt | Hge].
  - exfalso. lia.
  - reflexivity.
Qed.

Lemma classify_pinned_iff : forall p qk xA xB (Tn : nat),
  classify_tier p qk xA xB Tn = tier_pinned
  <-> (Z.of_nat Tn * (xA + xB) < p ^ qk)%Z.
Proof.
  intros p qk xA xB Tn. split.
  - apply classify_pinned_fwd.
  - apply classify_pinned_bwd.
Qed.

Lemma classify_subpin_iff : forall p qk xA xB (Tn : nat),
  classify_tier p qk xA xB Tn = tier_subpin
  <-> (p ^ qk <= Z.of_nat Tn * (xA + xB))%Z.
Proof.
  intros p qk xA xB Tn. split.
  - apply classify_subpin_fwd.
  - apply classify_subpin_bwd.
Qed.

Definition k_bound_ok (mn B : Z) : bool := (Z.abs mn <=? B)%Z.

(* ================================================================== *)
(* Section G. exact-zero backtest interface (work-item item 6).      *)
(* The 519/2000 vanishing census lives in z1/ZT-20B/ZB20f/ZT-21; this   *)
(* face consumes it only through the injection point S : nat -> bool. *)
(* Zero-cost: no census byte is recomputed here.                      *)
(* ================================================================== *)

Definition zero_count (S : nat -> bool) (K : nat) : nat :=
  length (filter S (seq 0 K)).

Lemma filter_len_le : forall (A : Type) (f : A -> bool) (l : list A),
  (length (filter f l) <= length l)%nat.
Proof.
  intros A f. induction l as [|a t IH]; cbn [filter length]; [lia |].
  destruct (f a); cbn [length]; lia.
Qed.

Lemma zero_count_le : forall (S : nat -> bool) (K : nat),
  (zero_count S K <= K)%nat.
Proof.
  intros S K. unfold zero_count.
  apply Nat.le_trans with (length (seq 0 K)).
  - apply filter_len_le.
  - rewrite seq_length. lia.
Qed.

Definition census_backtest (S : nat -> bool) (K : nat) (B : Z) : bool :=
  forallb (fun k => if S k then k_bound_ok 0 B else true) (seq 0 K).

(* [unconditional] soundness: every vanishing member inside the window *)
(* passes the bound face whenever the bound is nonnegative; the member *)
(* verdict rides mean_num = 0 exactly (zero cost, zero re-run).        *)
Lemma census_backtest_sound : forall (S : nat -> bool) (K : nat) (B : Z),
  census_backtest S K B = true -> 0 <= B ->
  forall k, (k < K)%nat -> S k = true -> (Z.abs 0 <= B)%Z.
Proof.
  intros S K B H HB k Hk HSk. unfold census_backtest in H.
  assert (Hmem : In k (seq 0 K)) by (apply in_seq; lia).
  specialize (proj1 (forallb_forall _ _) H _ Hmem) as Hf.
  cbv beta in Hf. rewrite HSk in Hf.
  cbn [k_bound_ok] in Hf. apply Z.leb_le in Hf. lia.
Qed.

(* ================================================================== *)
(* Section H. the translation face itself (work-item item 5).        *)
(* All carrier premises are explicit Section premises: the          *)
(* phase-coordinate matrix face G-ATG2-1 is not yet in the tree (cast volume  *)
(* gaps 1 to 3), so the instance truth stays open; the implications   *)
(* below are fully proven. No pre-claiming.                           *)
(* ================================================================== *)

Section TransFace.

Variable Adev Bref : matrix.
Variable p qk xA xB s : Z.
Variable T : nat.
Variable Btarget : Z.

(* deviation matrix well-formedness *)
Hypothesis HsA : square_m Adev.
Hypothesis HsB : square_m Bref.
Hypothesis HlenT : length Adev = T.
Hypothesis HlenTB : length Bref = T.
(* the shell congruence carrier premise (G-ATG2-1, not yet in the tree) *)
Hypothesis Hcong : zcongr_mat (p ^ qk) Adev Bref.
(* entry caps on both faces *)
Hypothesis HbA : forall i j, Z.abs (val_at Adev i j) <= xA.
Hypothesis HbB : forall i j, Z.abs (val_at Bref i j) <= xB.
(* uniform reference face (B-strip / B-coset shape, cast volume 2.5): *)
(* every reference row sums to the constant s                         *)
Hypothesis HBuni : forall i, (i < T)%nat -> rowsum Bref i = s.
Hypothesis HsBnd : Z.abs s <= xB.

(* [CONDITIONAL-carrier] pinned-tier exact transfer: zero transfer    *)
(* loss; the loss lives on the premise side (carrier construction).   *)
Theorem mean_num_pinned :
  (Z.of_nat T * (xA + xB) < p ^ qk)%Z ->
  mean_num Adev = Z.of_nat T * s.
Proof.
  intro Hpin.
  assert (HxA0 : 0 <= xA).
  { specialize (HbA 0%nat 0%nat).
    pose proof (Z.abs_nonneg (val_at Adev 0 0)). lia. }
  assert (HxB0 : 0 <= xB).
  { specialize (HbB 0%nat 0%nat).
    pose proof (Z.abs_nonneg (val_at Bref 0 0)). lia. }
  assert (Hroweq : forall i, (i < T)%nat -> rowsum Adev i = rowsum Bref i).
  { intros i Hi.
    apply (congr_pinned_eq (p ^ qk) (rowsum Adev i) (rowsum Bref i)
             (Z.of_nat (length Adev) * xA) (Z.of_nat (length Bref) * xB)).
    - apply (rowsum_congr (p ^ qk)). exact Hcong.
    - apply (rowsum_abs_cap Adev xA i); [exact HxA0 | exact HsA | exact HbA].
    - apply (rowsum_abs_cap Bref xB i); [exact HxB0 | exact HsB | exact HbB].
    - rewrite HlenT, HlenTB.
      replace (Z.of_nat T * xA + Z.of_nat T * xB)
        with (Z.of_nat T * (xA + xB)) by ring.
      exact Hpin. }
  rewrite <- HlenT. apply mean_num_eq_const.
  intros i Hi. rewrite HlenT in Hi.
  rewrite (Hroweq i Hi). apply HBuni. exact Hi.
Qed.

(* [CONDITIONAL-carrier] exact-zero face at a vanishing reference.    *)
Corollary mean_num_zero_pinned :
  (Z.of_nat T * (xA + xB) < p ^ qk)%Z -> s = 0 -> mean_num Adev = 0.
Proof.
  intros Hpin Hs0. rewrite (mean_num_pinned Hpin), Hs0. lia.
Qed.

(* [proven-implication] subpin-tier trivial cap (loss T^2, explicit). *)
Theorem mean_num_cap :
  Z.abs (mean_num Adev) <= Z.of_nat T * (Z.of_nat T * xA).
Proof.
  assert (HxA0 : 0 <= xA).
  { specialize (HbA 0%nat 0%nat).
    pose proof (Z.abs_nonneg (val_at Adev 0 0)). lia. }
  rewrite <- HlenT. apply mean_num_abs_cap; [exact HxA0 | exact HsA | exact HbA].
Qed.

(* [CONDITIONAL-carrier] tier-dispatched translation: the decay-tier  *)
(* classification with the explicit criterion deciding which face is  *)
(* certified. This is the machine form of the tier report.            *)
Theorem translated_bound_by_tier :
  match classify_tier p qk xA xB T with
  | tier_pinned =>
      mean_num Adev = Z.of_nat T * s
      /\ Z.abs (mean_num Adev) <= Z.of_nat T * xB
  | tier_subpin =>
      Z.abs (mean_num Adev) <= Z.of_nat T * (Z.of_nat T * xA)
  end.
Proof.
  destruct (classify_tier p qk xA xB T) eqn:E.
  - assert (Hlt : (Z.of_nat T * (xA + xB) < p ^ qk)%Z).
    { unfold classify_tier in E.
      destruct (Z.ltb_spec0 (Z.of_nat T * (xA + xB)) (p ^ qk))
        as [Hl | Hg]; [|discriminate].
      exact Hl. }
    split.
    + apply mean_num_pinned. exact Hlt.
    + rewrite (mean_num_pinned Hlt).
      assert (HT0 : 0 <= Z.of_nat T) by apply Nat2Z.is_nonneg.
      rewrite Z.abs_mul, (Z.abs_eq (Z.of_nat T) HT0).
      apply Z.mul_le_mono_nonneg_l;
        [apply Nat2Z.is_nonneg | exact HsBnd].
  - apply mean_num_cap.
Qed.

(* [CONDITIONAL-carrier] explicit target comparison: the caller       *)
(* injects the decay target (the log-face threshold stays a caller    *)
(* judgment); the meeting check is machine checked.                   *)
Theorem pinned_meets_target :
  (Z.of_nat T * (xA + xB) < p ^ qk)%Z ->
  (Z.abs (Z.of_nat T * s) <= Btarget)%Z ->
  k_bound_ok (mean_num Adev) Btarget = true.
Proof.
  intros Hpin Htgt. unfold k_bound_ok.
  rewrite (mean_num_pinned Hpin). apply Z.leb_le. exact Htgt.
Qed.

End TransFace.

(* ================================================================== *)
(* Section I. sweep: concrete instances and negative controls.      *)
(* Toy integer faces only; no series census bytes appear here.      *)
(* Entry-bound helpers go through change-conversion so that no Z.le   *)
(* goal is ever computed into a bare comparison normal form.          *)
(* ================================================================== *)

Definition bound_check (M : matrix) (x : Z) : bool :=
  forallb (fun row => forallb (fun v => (Z.abs v <=? x)%Z) row) M.

(* [unconditional] the entry-bound checker is sound on the val_at face; *)
(* out-of-range reads default to zero, covered by the nonnegativity.    *)
Lemma bound_check_true : forall (M : matrix) (x : Z),
  0 <= x -> bound_check M x = true ->
  (forall i j, Z.abs (val_at M i j) <= x)%Z.
Proof.
  intros M x Hx Hc i j. unfold bound_check in Hc.
  destruct (Nat.lt_ge_cases i (length M)) as [Hi | Hi].
  - assert (Hin : In (nth i M (@nil Z)) M) by (apply nth_In; exact Hi).
    assert (Hrow : forallb (fun v => (Z.abs v <=? x)%Z) (nth i M (@nil Z))
                   = true).
    { exact (proj1 (forallb_forall _ _) Hc (nth i M (@nil Z)) Hin). }
    unfold val_at, row_at.
    destruct (Nat.lt_ge_cases j (length (nth i M (@nil Z)))) as [Hj | Hj].
    + assert (Hin2 : In (nth j (nth i M (@nil Z)) 0%Z) (nth i M (@nil Z)))
        by (apply nth_In; exact Hj).
      pose proof (proj1 (forallb_forall _ _) Hrow
                    (nth j (nth i M (@nil Z)) 0%Z) Hin2) as Hvb.
      cbv beta in Hvb. apply Z.leb_le in Hvb. exact Hvb.
    + rewrite nth_overflow by exact Hj. lia.
  - unfold val_at, row_at.
    assert (Hof : nth i M (@nil Z) = (@nil Z))
      by (apply nth_overflow; exact Hi).
    rewrite Hof.
    rewrite nth_overflow by (cbn [length]; lia).
    lia.
Qed.

(* CS special case instances *)
Example bat_cs_pos :
  zsum [3;-1;4] * zsum [3;-1;4]
  <= Z.of_nat (length [3;-1;4]) * zsumsq [3;-1;4].
Proof. apply cs_list. Qed.

Example bat_cs_unit :
  zsum [1;1] * zsum [1;1] <= Z.of_nat (length [1;1]) * zsumsq [1;1].
Proof. apply cs_list. Qed.

(* tier classification instances, including the strict boundary (NC-c) *)
Example bat_classify_pinned : classify_tier 5 3 1 1 4 = tier_pinned.
Proof. vm_compute. reflexivity. Qed.

Example bat_classify_subpin : classify_tier 2 1 3 3 4 = tier_subpin.
Proof. vm_compute. reflexivity. Qed.

Example bat_classify_boundary : classify_tier 2 2 1 1 2 = tier_subpin.
Proof. vm_compute. reflexivity. Qed.

(* NC-a: congruence check rejects a tampered matrix *)
Example bat_congr_check_nc :
  congr_check 4 [[3;0];[0;3]] [[1;0];[0;1]] = false.
Proof. vm_compute. reflexivity. Qed.

(* NC-b: census backtest rejects a negative bound *)
Example bat_census_nc :
  census_backtest (fun _ => true) 5 (-1)%Z = false.
Proof. vm_compute. reflexivity. Qed.

(* toy census face: member k = 3 inside K = 8 passes with B = 0 *)
Example bat_census_ok :
  census_backtest (fun k => Nat.eqb k 3%nat) 8 0%Z = true.
Proof. vm_compute. reflexivity. Qed.

(* end-to-end ATG-1 leaf consumption: Sawin bridge on a toy pair *)
Example bat_sawin_bridge : rank_ge [[9;0];[0;9]] 2.
Proof.
  apply (sawin_bridge [[9;0];[0;9]] [[1;0];[0;1]] 2 3 1 2).
  - lia.
  - lia.
  - lia.
  - apply rect_check_true. vm_compute. reflexivity.
  - apply rect_check_true. vm_compute. reflexivity.
  - reflexivity.
  - apply (congr_check_true 8 [[9;0];[0;9]] [[1;0];[0;1]]).
    + apply rect_check_true. vm_compute. reflexivity.
    + apply rect_check_true. vm_compute. reflexivity.
    + reflexivity.
    + lia.
    + vm_compute. reflexivity.
  - apply (bound_check_true [[1;0];[0;1]] 1);
      [lia | vm_compute; reflexivity].
  - apply (proj2 (rank_ge_iff [[1;0];[0;1]] 2)). vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

(* Hadamard cap consumption with the factorial loss coefficient *)
Example bat_hadamard_cap :
  Z.abs (det (submatrix [[9;0];[0;9]] [0;1]%nat [0;1]%nat))
  <= fact 2 * 9 ^ 2.
Proof.
  apply (hadamard_cap_minor [[9;0];[0;9]] [0;1]%nat [0;1]%nat 9 2).
  - lia.
  - reflexivity.
  - reflexivity.
  - apply rect_check_true. vm_compute. reflexivity.
  - apply (bound_check_true [[9;0];[0;9]] 9);
      [lia | vm_compute; reflexivity].
  - assert (Hl : length [[9;0];[0;9]] = 2%nat) by reflexivity.
    unfold in_range_rows. rewrite Hl. repeat constructor.
  - assert (Hrl : row_len [[9;0];[0;9]] = 2%nat) by reflexivity.
    unfold in_range_cols. rewrite Hrl. repeat constructor.
Qed.

(* mean cap consumption (T^2 loss face) *)
Example bat_mean_cap :
  Z.abs (mean_num [[9;0];[0;9]]) <= Z.of_nat 2 * (Z.of_nat 2 * 9).
Proof.
  apply (mean_num_abs_cap [[9;0];[0;9]] 9).
  - lia.
  - apply rect_check_true. vm_compute. reflexivity.
  - apply (bound_check_true [[9;0];[0;9]] 9);
      [lia | vm_compute; reflexivity].
Qed.

(* pinned-tier exact transfer, end to end on the toy face *)
Example bat_pinned_transfer : mean_num [[1]] = Z.of_nat 1 * 1.
Proof.
  apply (mean_num_pinned [[1]] [[1]] 2 2 1 1 1 1).
  - apply rect_check_true. vm_compute. reflexivity.
  - apply rect_check_true. vm_compute. reflexivity.
  - reflexivity.
  - reflexivity.
  - apply (congr_check_true 4 [[1]] [[1]]).
    + apply rect_check_true. vm_compute. reflexivity.
    + apply rect_check_true. vm_compute. reflexivity.
    + reflexivity.
    + lia.
    + vm_compute. reflexivity.
  - apply (bound_check_true [[1]] 1); [lia | vm_compute; reflexivity].
  - apply (bound_check_true [[1]] 1); [lia | vm_compute; reflexivity].
  - intros [|i'] Hi; [reflexivity | lia].
  - lia.
  - replace (2 ^ 2) with 4%Z by reflexivity. lia.
Qed.

(* exact-zero face, end to end on the toy face *)
Example bat_exact_zero : mean_num [[0]] = Z.of_nat 1 * 0.
Proof.
  apply (mean_num_zero_pinned [[0]] [[0]] 2 1 0 0 0 1).
  - apply rect_check_true. vm_compute. reflexivity.
  - apply rect_check_true. vm_compute. reflexivity.
  - reflexivity.
  - reflexivity.
  - apply (congr_check_true 2 [[0]] [[0]]).
    + apply rect_check_true. vm_compute. reflexivity.
    + apply rect_check_true. vm_compute. reflexivity.
    + reflexivity.
    + lia.
    + vm_compute. reflexivity.
  - apply (bound_check_true [[0]] 0); [lia | vm_compute; reflexivity].
  - apply (bound_check_true [[0]] 0); [lia | vm_compute; reflexivity].
  - intros [|i'] Hi; [reflexivity | lia].
  - lia.
  - replace (2 ^ 1) with 2%Z by reflexivity.
    replace (Z.of_nat 1 * (0 + 0)) with 0%Z by ring.
    lia.
  - reflexivity.
Qed.

(* ================================================================== *)
(* Section J. layer ledger of this face (ATG two-layer rule).     *)
(*   proven in this file: cs_list, zsumsq_cap, congr_pinned_eq,       *)
(*   rowsum/mean_num face lemmas, sawin_bridge, hadamard_cap_minor,   *)
(*   classify iff pair, census_backtest_sound, TransFace theorems     *)
(*   (conditional forms with explicit premises), sweep examples.    *)
(*   statement faces only: none carried without proof in this file.   *)
(*   claim layer (ATG paper, GRH/abc/BSD): zero entry.                *)
(*   census data face (519/2000): injection-point consumption only.   *)
(* ================================================================== *)

Print Assumptions cs_list.
Print Assumptions congr_pinned_eq.
Print Assumptions sawin_bridge.
Print Assumptions hadamard_cap_minor.
Print Assumptions classify_pinned_iff.
Print Assumptions classify_subpin_iff.
Print Assumptions census_backtest_sound.
Print Assumptions mean_num_pinned.
Print Assumptions mean_num_zero_pinned.
Print Assumptions mean_num_cap.
Print Assumptions translated_bound_by_tier.
Print Assumptions pinned_meets_target.
