(* Mission. delta_transfer_face module (pi-norm formalization batch SETCI-RSI-ZBY58-001).
   Dependencies. the standard library.
   References. pi-norm formalization items RED32-007..014 (batch SETCI-RSI-ZBY58-001).
   Constructivity. scan-clean: admission-free and postulate-free.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ========================================================================= *)
(* delta_transfer_face.v -- item T2: generic delta-transfer invariance       *)
(* RED32-011 transfer gap-coverage, slot 2, batch SETCI-RSI-ZBY58-001        *)
(*                                                                           *)
(* Mission.  Rational-exact delta-transfer instrument at the Weyl-sum face:  *)
(*           for two rational sequences x, y related pointwise by            *)
(*           y k == x k + delta k, the normalized Weyl sums move by at most  *)
(*            Qabs(h) * max_{k<n} |delta k|  (same bound: h * max|delta_n|), *)
(*           plus the statement-face corollary: delta -> 0 transfers         *)
(*           equidistribution (distance-kernel Weyl face) in both directions.*)
(*                                                                           *)
(* Kernel face.  wh h u = distZ(h * u) with distZ(u) the rational distance   *)
(*           from u to the nearest integer.  The complex Weyl sum            *)
(*           sum e^{2pi i h x_k} is not a rational object; this instrument   *)
(*           lives on its rational carrier (the distance-to-nearest-integer  *)
(*           form of Weyl's criterion: equidistribution iff for all h<>0,    *)
(*           mean(distZ(h*x_k)) -> 1/4).  On this carrier the exact constant *)
(*           is h (the classical exponential-sum chord bound is 2*pi*h);     *)
(*            the stated inequality is reproduced verbatim here.             *)
(*                                                                           *)
(* Coordinates (read-only citation, paths-not-contents):                     *)
(*           pn3_bailey_crandall.v:85-87  ln2_r / ln2_orbit (analogue orbit) *)
(*           pn3_bailey_crandall.v:598-602 hypothesisA_bbp_pi__normal16     *)
(*            pn3_bailey_crandall.v:613-614 bbp16_pending_face (open item)   *)
(*           wave-insight/weyl/findings/report.md (2001-slot pinned ledger) *)
(*           OUT/pi-zeng/SHARED-BRIEF-PI-NORM.md (pi-zeng return pack,       *)
(*            md5 1108b0d6e4675a74efda13dc1c24270d).                        *)
(*                                                                           *)
(* Constructivity. admission-free and postulate-free; plain QArith         *)
(*            Prop-level dialect per the RED32 family precedent              *)
(*           (wave-red32-010/hya_limb2_vp2.v:36).  Every theorem labeled     *)
(*           unconditional or CONDITIONAL inline.  Statement-premise        *)
(*           carriers are realized as named Definition faces passed as      *)
(*           explicit premises (pn3_bailey_crandall.v:600 HypothesisA       *)
(*           pattern), so Print Assumptions reads Closed under the global   *)
(*           context.  Order chains run on Qle_trans/Qplus_le_compat and   *)
(*           stdlib field facts (Qmult_inv_r, Qdiv_mult_l, Qle_shift_div_r, *)
(*           Qinv_lt_0_compat, Qmult_le_compat_r); lia/nia fire on          *)
(*           Z-level subgoals only.                                          *)
(* Honest anchors (E-a). No normality claim, no distribution claim:          *)
(*           UnifDistFace is a statement face only; no orbit is asserted to  *)
(*           satisfy it.  No pi/ln2 delta is instantiated here (the          *)
(*            migration-face condition chain is handled by T1 / the G3 link).*)
(* Build.    coqc -native-compiler no -bytecode-compiler yes                *)
(*           -Q <this dir> "" delta_transfer_face.v                          *)
(*           (flags per pn3_bailey_crandall.v:27-28 Build convention.)       *)
(* ========================================================================= *)

From Stdlib Require Import NArith ZArith QArith Qminmax Qabs Lia Lqa.

Open Scope Q_scope.

(* -- 1. The rational distance-to-nearest-integer kernel -- *)

Definition qdenZ (u : Q) : Z := Z.pos (Qden u).

Definition qfrac01 (u : Q) : Q :=
  Qmake (Z.modulo (Qnum u) (qdenZ u)) (Qden u).

Definition distZ_num (a : Z) (p : positive) : Z :=
  Z.min (Z.modulo a (Z.pos p)) (Z.pos p - Z.modulo a (Z.pos p)).

Definition distZ (u : Q) : Q :=
  Qmake (distZ_num (Qnum u) (Qden u)) (Qden u).

Definition qnear (u : Q) : Z :=
  let r := Z.modulo (Qnum u) (qdenZ u) in
  if Z.leb r (Z.pos (Qden u) - r)
  then Z.div (Qnum u) (qdenZ u)
  else Z.succ (Z.div (Qnum u) (qdenZ u)).

Definition wh (h : Z) (u : Q) : Q := distZ (inject_Z h * u).

Fixpoint qsum (f : nat -> Q) (n : nat) : Q :=
  match n with
  | O => 0
  | S m => qsum f m + f m
  end.

Fixpoint max_abs (f : nat -> Q) (n : nat) : Q :=
  match n with
  | O => 0
  | S m =>
      if Qle_bool (Qabs (f m)) (max_abs f m)
      then max_abs f m
      else Qabs (f m)
  end.

Definition meanW (h : Z) (x : nat -> Q) (n : nat) : Q :=
  qsum (fun k => wh h (x k)) n / inject_Z (Z.of_nat n).

(* -- 2. Q-level abs helpers (self-contained; lia on Z subgoals only) -- *)

(* unconditional *)
Lemma qabs_nonneg : forall q : Q, 0 <= Qabs q.
Proof.
  intros [n d]. unfold Qle. simpl. lia.
Qed.

(* unconditional *)
Lemma qabs_leq_self : forall q : Q, q <= Qabs q.
Proof.
  intros [n d].
  assert (Hp : (0 < Z.pos d)%Z) by apply Pos2Z.is_pos.
  unfold Qle. simpl.
  destruct (Z_le_gt_dec 0 n) as [H | H].
  - rewrite Z.abs_eq by lia. lia.
  - rewrite <- Z.abs_opp. rewrite Z.abs_eq by lia. lia.
Qed.

(* unconditional *)
Lemma qabs_leq_neg : forall q : Q, - q <= Qabs q.
Proof.
  intros [n d].
  assert (Hp : (0 < Z.pos d)%Z) by apply Pos2Z.is_pos.
  unfold Qle. simpl.
  destruct (Z_le_gt_dec 0 n) as [H | H].
  - rewrite Z.abs_eq by lia. lia.
  - rewrite <- Z.abs_opp. rewrite Z.abs_eq by lia. lia.
Qed.

(* unconditional *)
Lemma qabs_opp : forall q : Q, Qabs (- q) == Qabs q.
Proof.
  intros [n d]. unfold Qeq. simpl. rewrite Z.abs_opp. reflexivity.
Qed.

(* unconditional *)
Lemma qabs_resq : forall a b : Q, a == b -> Qabs a == Qabs b.
Proof. intros a b H. rewrite H. reflexivity. Qed.

(* unconditional (pair-face premise: logical-eq disequality on          *)
(*  non-canonical Q pairs is meaningless, so the premise lives on Z)     *)
Lemma qabs_pos : forall (n : Z) (p : positive), n <> 0%Z -> 0 < Qabs (Qmake n p).
Proof.
  intros n p Hn.
  destruct n as [|p'|p'].
  - exfalso. apply Hn. reflexivity.
  - change (Qabs (Qmake (Z.pos p') p)) with (Qmake (Z.abs (Z.pos p')) p).
    change (Z.abs (Z.pos p')) with (Z.pos p').
    unfold Qlt. simpl. lia.
  - change (Qabs (Qmake (Z.neg p') p)) with (Qmake (Z.abs (Z.neg p')) p).
    change (Z.abs (Z.neg p')) with (Z.pos p').
    unfold Qlt. simpl. lia.
Qed.

(* unconditional: conclude an abs bound from the two one-sided bounds *)
Lemma qabs_le_from_sides : forall x c : Q, x <= c -> - x <= c -> Qabs x <= c.
Proof.
  intros [xn xd] [cn cd] H1 H2.
  assert (Hp : (0 < Z.pos xd)%Z) by apply Pos2Z.is_pos.
  unfold Qle in *; simpl in *.
  destruct (Z_le_gt_dec 0 xn) as [Hpos | Hneg].
  - rewrite Z.abs_eq by lia. exact H1.
  - rewrite <- Z.abs_opp. rewrite Z.abs_eq by lia. exact H2.
Qed.

(* unconditional *)
Lemma qabs_triangle : forall a b : Q, Qabs (a + b) <= Qabs a + Qabs b.
Proof.
  intros a b.
  assert (Ha1 := qabs_leq_self a).
  assert (Ha2 := qabs_leq_neg a).
  assert (Hb1 := qabs_leq_self b).
  assert (Hb2 := qabs_leq_neg b).
  apply qabs_le_from_sides.
  - apply (Qle_trans _ (Qabs a + Qabs b)).
    + apply Qplus_le_compat; [ exact Ha1 | exact Hb1 ].
    + apply Qle_refl.
  - assert (E : - (a + b) == - a + - b) by ring.
    rewrite E.
    apply (Qle_trans _ (Qabs a + Qabs b)).
    + apply Qplus_le_compat; [ exact Ha2 | exact Hb2 ].
    + apply Qle_refl.
Qed.

(* unconditional *)
Lemma qabs_mult : forall a b : Q, Qabs (a * b) == Qabs a * Qabs b.
Proof.
  intros [an ad] [bn bd].
  unfold Qmult, Qabs, Qeq. simpl.
  rewrite Z.abs_mul. reflexivity.
Qed.

(* unconditional *)
Lemma qabs_of_nonneg : forall x : Q, 0 <= x -> Qabs x == x.
Proof.
  intros [n d] H.
  assert (Hp : (0 < Z.pos d)%Z) by apply Pos2Z.is_pos.
  unfold Qle in H; simpl in H.
  unfold Qabs, Qeq. simpl.
  destruct (Z_le_gt_dec 0 n) as [Hc | Hc].
  - rewrite Z.abs_eq by exact Hc. reflexivity.
  - exfalso. lia.
Qed.

(* -- 3. Kernel lemmas (all unconditional) -- *)

(* unconditional *)
Lemma qdenZ_pos : forall u : Q, (0 < qdenZ u)%Z.
Proof. intros u. unfold qdenZ. apply Pos2Z.is_pos. Qed.

(* unconditional *)
Lemma qnumqden : forall u : Q, u == Qmake (Qnum u) (Qden u).
Proof. intros [a p]. reflexivity. Qed.

(* unconditional: distZ_num a p <= |a - m*p| for every integer m *)
Lemma distZ_num_le_core : forall (a : Z) (p : positive) (m : Z),
  (distZ_num a p <= Z.abs (a - m * Z.pos p))%Z.
Proof.
  intros a p m.
  assert (Hp : (0 < Z.pos p)%Z) by apply Pos2Z.is_pos.
  assert (Hnz : (Z.pos p <> 0)%Z) by lia.
  assert (Heq := Zmod_eq_full a (Z.pos p) Hnz).
  assert (Hb := Z.mod_pos_bound a (Z.pos p) Hp).
  unfold distZ_num.
  destruct (Z_le_gt_dec m (Z.div a (Z.pos p))) as [Hj | Hj].
  - assert (Hs : (Z.modulo a (Z.pos p) <= a - m * Z.pos p)%Z).
    { rewrite Heq.
      assert (Hm2 : (m * Z.pos p <= Z.div a (Z.pos p) * Z.pos p)%Z).
      { exact (proj1 (Z.mul_le_mono_pos_r m (Z.div a (Z.pos p))
                       (Z.pos p) Hp) Hj). }
      lia. }
    assert (Hs0 : (0 <= a - m * Z.pos p)%Z).
    { apply (Z.le_trans _ (Z.modulo a (Z.pos p))); lia. }
    rewrite Z.abs_eq by exact Hs0.
    apply (Z.le_trans _ (Z.modulo a (Z.pos p))); lia.
  - assert (Hs : (a - m * Z.pos p <= Z.modulo a (Z.pos p) - Z.pos p)%Z).
    { rewrite Heq.
      assert (Hlt2 : (Z.div a (Z.pos p) <= m - 1)%Z) by lia.
      assert (Hm2 : (Z.div a (Z.pos p) * Z.pos p <= m * Z.pos p - Z.pos p)%Z).
      { assert (Hpre : (Z.div a (Z.pos p) * Z.pos p
                        <= (m - 1) * Z.pos p)%Z).
        { exact (proj1 (Z.mul_le_mono_pos_r (Z.div a (Z.pos p)) (m - 1)
                          (Z.pos p) Hp) Hlt2). }
        assert (Er : ((m - 1) * Z.pos p = (m * Z.pos p - Z.pos p))%Z) by ring.
        rewrite Er in Hpre. exact Hpre. }
      lia. }
    assert (Hs0 : (0 <= - (a - m * Z.pos p))%Z).
    { apply (Z.le_trans _ (Z.pos p - Z.modulo a (Z.pos p)));
        [ lia | lia ]. }
    rewrite <- Z.abs_opp.
    rewrite Z.abs_eq by exact Hs0.
    apply (Z.le_trans _ (Z.pos p - Z.modulo a (Z.pos p))); lia.
Qed.

(* unconditional: distZ u <= |u - m| for every integer m (minimality) *)
Lemma distZ_le_abs : forall (u : Q) (m : Z),
  distZ u <= Qabs (u - inject_Z m).
Proof.
  intros [a p] m.
  assert (Hp : (0 < Z.pos p)%Z) by apply Pos2Z.is_pos.
  assert (Hcore := distZ_num_le_core a p m).
  unfold distZ, Qminus, inject_Z, Qabs, Qle.
  simpl.
  rewrite ?Pos.mul_1_r, ?Z.mul_1_r.
  nia.
Qed.

(* unconditional: the distance is realized at the nearest integer *)
Lemma distZ_realized : forall u : Q,
  distZ u == Qabs (u - inject_Z (qnear u)).
Proof.
  intros [a p].
  assert (Hp : (0 < Z.pos p)%Z) by apply Pos2Z.is_pos.
  assert (Hnz : (Z.pos p <> 0)%Z) by lia.
  assert (Heq := Zmod_eq_full a (Z.pos p) Hnz).
  assert (Hb := Z.mod_pos_bound a (Z.pos p) Hp).
  change (qnear (Qmake a p))
    with (if Z.leb (Z.modulo a (Z.pos p)) (Z.pos p - Z.modulo a (Z.pos p))
          then Z.div a (Z.pos p)
          else Z.succ (Z.div a (Z.pos p))).
  change (distZ (Qmake a p))
    with (Qmake (Z.min (Z.modulo a (Z.pos p))
                       (Z.pos p - Z.modulo a (Z.pos p))) p).
  destruct (Z.leb (Z.modulo a (Z.pos p)) (Z.pos p - Z.modulo a (Z.pos p)))
    eqn:Hcase.
  - apply Z.leb_le in Hcase.
    unfold Qeq. cbn [Qminus Qopp Qplus Qabs Qnum Qden inject_Z].
    rewrite Z.min_l by exact Hcase.
    assert (Hz : (0 <= a * 1 + - (Z.div a (Z.pos p)) * Z.pos p)%Z) by lia.
    rewrite Z.abs_eq by exact Hz.
    rewrite (Zmod_eq_full a (Z.pos p) Hnz), ?Pos.mul_1_r.
    ring.
  - apply Z.leb_gt in Hcase.
    unfold Qeq. cbn [Qminus Qopp Qplus Qabs Qnum Qden inject_Z].
    rewrite Z.min_r by lia.
    rewrite <- Z.abs_opp.
    assert (Hz : (0 <= - (a * 1
                   + - Z.succ (Z.div a (Z.pos p)) * Z.pos p))%Z) by lia.
    rewrite Z.abs_eq by exact Hz.
    rewrite (Zmod_eq_full a (Z.pos p) Hnz), ?Pos.mul_1_r.
    ring.
Qed.

(* unconditional: subtract a known addend from an upper bound *)
Lemma qsub_le_of_le_add : forall a b c : Q, a <= b + c -> a - c <= b.
Proof.
  intros a b c H.
  apply (Qle_trans _ ((b + c) + - c)).
  - apply Qplus_le_compat; [ exact H | apply Qle_refl ].
  - assert (Er : (b + c) + - c == b) by ring.
    rewrite Er. apply Qle_refl.
Qed.

(* unconditional *)
Lemma qplus_le_r : forall x y : Q, 0 <= y -> x <= x + y.
Proof.
  intros x y Hy.
  apply (Qle_trans _ (x + 0)).
  - assert (E0 : x + 0 == x) by ring.
    rewrite E0. apply Qle_refl.
  - apply Qplus_le_compat; [ apply Qle_refl | exact Hy ].
Qed.

(* unconditional (the TRUE direction: halving a bound under nonneg A) *)
Lemma qle_half_pos : forall A B : Q, 0 <= A -> 2 * A <= B -> A <= B.
Proof.
  intros A B HA H.
  apply (Qle_trans _ (2 * A)).
  - apply (Qle_trans _ (A + A)).
    + apply qplus_le_r. exact HA.
    + assert (E : A + A == 2 * A) by ring.
      rewrite E. apply Qle_refl.
  - exact H.
Qed.

(* unconditional: the distZ kernel is 1-Lipschitz *)
Lemma distZ_lip : forall u v : Q, Qabs (distZ u - distZ v) <= Qabs (u - v).
Proof.
  intros u v.
  assert (Hvu : Qabs (v - u) == Qabs (u - v)).
  { rewrite <- (qabs_opp (u - v)). apply qabs_resq. ring. }
  assert (H1 : distZ u <= Qabs (u - inject_Z (qnear v))) by apply distZ_le_abs.
  assert (H2 : distZ v == Qabs (v - inject_Z (qnear v))) by apply distZ_realized.
  assert (H3 : Qabs (u - inject_Z (qnear v))
               <= Qabs (u - v) + Qabs (v - inject_Z (qnear v))).
  { assert (Er : u - inject_Z (qnear v)
                 == (u - v) + (v - inject_Z (qnear v))) by ring.
    rewrite Er.
    apply qabs_triangle. }
  assert (Hchain : distZ u <= Qabs (u - v) + distZ v).
  { apply (Qle_trans _ (Qabs (u - v) + Qabs (v - inject_Z (qnear v)))).
    - apply (Qle_trans _ (Qabs (u - inject_Z (qnear v)))).
      + exact H1.
      + exact H3.
    - rewrite <- H2. apply Qle_refl. }
  assert (H4 : distZ u - distZ v <= Qabs (u - v))
    by (apply (qsub_le_of_le_add (distZ u) (Qabs (u - v)) (distZ v));
        exact Hchain).
  assert (H1' : distZ v <= Qabs (v - inject_Z (qnear u))) by apply distZ_le_abs.
  assert (H2' : distZ u == Qabs (u - inject_Z (qnear u))) by apply distZ_realized.
  assert (H3' : Qabs (v - inject_Z (qnear u))
                <= Qabs (u - v) + Qabs (u - inject_Z (qnear u))).
  { assert (Er : v - inject_Z (qnear u)
                 == (v - u) + (u - inject_Z (qnear u))) by ring.
    rewrite Er, <- Hvu.
    apply qabs_triangle. }
  assert (Hpre : distZ v <= Qabs (u - v) + distZ u).
  { apply (Qle_trans _ (Qabs (u - v) + Qabs (u - inject_Z (qnear u)))).
    - apply (Qle_trans _ (Qabs (v - inject_Z (qnear u)))).
      + exact H1'.
      + exact H3'.
    - rewrite <- H2'. apply Qle_refl. }
  assert (H4' : - (distZ u - distZ v) <= Qabs (u - v)).
  { assert (Hreg := qsub_le_of_le_add (distZ v) (Qabs (u - v)) (distZ u) Hpre).
    assert (Eq : - (distZ u - distZ v) == distZ v - distZ u) by ring.
    rewrite Eq. exact Hreg. }
  apply qabs_le_from_sides; assumption.
Qed.

(* unconditional: the scaled kernel is |h|-Lipschitz *)
Lemma wh_lip : forall (h : Z) (u v : Q),
  Qabs (wh h u - wh h v) <= Qabs (inject_Z h) * Qabs (u - v).
Proof.
  intros h u v.
  unfold wh.
  assert (Hk : Qabs (distZ (inject_Z h * u) - distZ (inject_Z h * v))
               <= Qabs (inject_Z h * u - inject_Z h * v)) by apply distZ_lip.
  assert (Hsplit : inject_Z h * u - inject_Z h * v == inject_Z h * (u - v))
    by ring.
  rewrite Hsplit in Hk.
  rewrite qabs_mult in Hk.
  exact Hk.
Qed.

(* unconditional *)
Lemma inj_nat_pos : forall n : nat, (0 < n)%nat -> 0 < inject_Z (Z.of_nat n).
Proof.
  intros [|m] H.
  - lia.
  - unfold inject_Z, Qlt. simpl. lia.
Qed.

(* unconditional *)
Lemma inj_nat_nonneg : forall n : nat, 0 <= inject_Z (Z.of_nat n).
Proof.
  intros [|m].
  - apply Qle_refl.
  - unfold inject_Z, Qle. simpl. lia.
Qed.

(* unconditional *)
Lemma inj_nat_mono : forall m n : nat, (m <= n)%nat ->
  inject_Z (Z.of_nat m) <= inject_Z (Z.of_nat n).
Proof.
  intros m n H.
  unfold inject_Z, Qle. simpl.
  lia.
Qed.

(* -- 4. Finite-sum lemmas (all unconditional) -- *)

(* unconditional *)
Lemma qsum_ext : forall (f g : nat -> Q) (n : nat),
  (forall k, (k < n)%nat -> f k == g k) -> qsum f n == qsum g n.
Proof.
  intros f g n. induction n as [|m IH]; intros H.
  - reflexivity.
  - simpl. rewrite IH by (intros; apply H; lia).
    rewrite (H m) by lia. reflexivity.
Qed.

(* unconditional *)
Lemma qsum_sub : forall (f g : nat -> Q) (n : nat),
  qsum f n - qsum g n == qsum (fun k => f k - g k) n.
Proof.
  intros f g n. induction n as [|m IH].
  - reflexivity.
  - simpl.
    assert (E : qsum f m + f m - (qsum g m + g m)
                == (qsum f m - qsum g m) + (f m - g m)) by ring.
    rewrite E, <- IH. ring.
Qed.

(* unconditional *)
Lemma qsum_le : forall (f g : nat -> Q) (n : nat),
  (forall k, (k < n)%nat -> f k <= g k) -> qsum f n <= qsum g n.
Proof.
  intros f g n. induction n as [|m IH]; intros H.
  - apply Qle_refl.
  - simpl. assert (Hb : qsum f m <= qsum g m)
      by (apply IH; intros; apply H; lia).
    assert (Hm : f m <= g m) by (apply H; lia).
    apply Qplus_le_compat; assumption.
Qed.

(* unconditional *)
Lemma qsum_abs_nonneg : forall (f : nat -> Q) (n : nat),
  0 <= qsum (fun k => Qabs (f k)) n.
Proof.
  intros f n. induction n as [|m IH].
  - apply Qle_refl.
  - simpl. apply (Qle_trans _ (qsum (fun k => Qabs (f k)) m)).
    + exact IH.
    + apply qplus_le_r. apply qabs_nonneg.
Qed.

(* unconditional *)
Lemma qsum_abs_triangle : forall (f : nat -> Q) (n : nat),
  Qabs (qsum f n) <= qsum (fun k => Qabs (f k)) n.
Proof.
  intros f n. induction n as [|m IH].
  - simpl. apply Qle_refl.
  - simpl. assert (H := qabs_triangle (qsum f m) (f m)).
    apply (Qle_trans _ (Qabs (qsum f m) + Qabs (f m))).
    + exact H.
    + apply Qplus_le_compat; [ exact IH | apply Qle_refl ].
Qed.

(* unconditional *)
Lemma qsum_const_mult : forall (f : nat -> Q) (n : nat) (c : Q),
  qsum (fun k => c * f k) n == c * qsum f n.
Proof.
  intros f n c. induction n as [|m IH].
  - simpl. ring.
  - simpl. rewrite IH. ring.
Qed.

(* unconditional *)
Lemma qsum_le_const : forall (f : nat -> Q) (n : nat) (c : Q),
  (forall k, (k < n)%nat -> f k <= c) ->
  qsum f n <= inject_Z (Z.of_nat n) * c.
Proof.
  intros f n c. induction n as [|m IH]; intros H.
  - simpl. rewrite Qmult_0_l. apply Qle_refl.
  - assert (Hi : inject_Z (Z.pos (Pos.of_succ_nat m))
                 == inject_Z (Z.of_nat m) + 1).
    { unfold inject_Z, Qplus, Qeq. simpl. lia. }
    rewrite Hi.
    assert (Er : (inject_Z (Z.of_nat m) + 1) * c
                 == inject_Z (Z.of_nat m) * c + c) by ring.
    rewrite Er.
    assert (Hrest : qsum f m <= inject_Z (Z.of_nat m) * c).
    { apply IH. intros k Hk. apply H. lia. }
    assert (Hk : f m <= c) by (apply H; lia).
    apply Qplus_le_compat; assumption.
Qed.

(* unconditional *)
Lemma qsum_mono_nonneg : forall (f : nat -> Q) (n m : nat),
  (forall k, 0 <= f k) -> (n <= m)%nat -> qsum f n <= qsum f m.
Proof.
  intros f n m Hf. induction m as [|m' IH]; intros Hle.
  - assert (Hn : (n = 0)%nat) by lia. subst n. apply Qle_refl.
  - destruct (Nat.eq_dec n (S m')) as [Heq | Hlt].
    + subst n. apply Qle_refl.
    + assert (Hnm : (n <= m')%nat) by lia.
      assert (Hb := IH Hnm).
      simpl. assert (Hfm : 0 <= f m') by apply Hf.
      apply (Qle_trans _ (qsum f m')).
      * exact Hb.
      * apply qplus_le_r. exact Hfm.
Qed.

(* unconditional *)
Lemma qle_bool_spec : forall x y : Q, Qle_bool x y = true <-> x <= y.
Proof.
  intros [an ad] [bn bd].
  unfold Qle_bool, Qle. simpl.
  split; [ apply Z.leb_le | apply Z.leb_le ].
Qed.

(* unconditional *)
Lemma qle_bool_gt : forall x y : Q, Qle_bool x y = false -> y <= x.
Proof.
  intros [an ad] [bn bd].
  unfold Qle_bool, Qle. simpl.
  intros H. apply Z.leb_gt in H. lia.
Qed.

(* unconditional *)
Lemma max_abs_ub : forall (f : nat -> Q) (n k : nat),
  (k < n)%nat -> Qabs (f k) <= max_abs f n.
Proof.
  intros f n. induction n as [|m IH]; intros k Hk.
  - lia.
  - simpl. destruct (Qle_bool (Qabs (f m)) (max_abs f m)) eqn:E.
    + destruct (Nat.eq_dec k m) as [Heq | Hne].
      * subst k.
        apply (proj1 (qle_bool_spec (Qabs (f m)) (max_abs f m))); exact E.
      * apply IH. lia.
    + destruct (Nat.eq_dec k m) as [Heq | Hne].
      * subst k. apply Qle_refl.
      * assert (Hgt : max_abs f m <= Qabs (f m)) by (apply qle_bool_gt; exact E).
        apply (Qle_trans _ (max_abs f m)).
        -- apply IH. lia.
        -- exact Hgt.
Qed.

(* unconditional *)
Lemma qsum_prefix_bound : forall (delta : nat -> Q) (N0 n : nat) (M : Q),
  (forall k, (N0 <= k)%nat -> Qabs (delta k) <= M) ->
  qsum (fun k => Qabs (delta k)) n
  <= qsum (fun k => Qabs (delta k)) N0 + inject_Z (Z.of_nat n) * M.
Proof.
  intros delta N0 n M H.
  assert (HM : 0 <= M).
  { assert (Hx := H N0 (Nat.le_refl N0)).
    assert (Hnn := qabs_nonneg (delta N0)).
    exact (Qle_trans _ _ _ Hnn Hx). }
  assert (Hnn := qsum_abs_nonneg delta N0).
  induction n as [|m IH].
  - simpl.
    assert (Hz : inject_Z (0%Z) == 0) by reflexivity.
    rewrite Hz.
    apply (Qle_trans _ (qsum (fun k => Qabs (delta k)) N0)).
    + exact Hnn.
    + apply qplus_le_r.
      apply Qmult_le_0_compat; [ apply Qle_refl | exact HM ].
  - simpl. destruct (le_lt_dec N0 m) as [Hge | Hlt].
    + assert (Hdm : Qabs (delta m) <= M) by (apply H; lia).
      assert (Hi : inject_Z (Z.pos (Pos.of_succ_nat m))
                   == inject_Z (Z.of_nat m) + 1).
      { unfold inject_Z, Qplus, Qeq. simpl. lia. }
      rewrite Hi.
      assert (Er : (inject_Z (Z.of_nat m) + 1) * M
                   == inject_Z (Z.of_nat m) * M + M) by ring.
      rewrite Er.
      assert (Er2 : qsum (fun k => Qabs (delta k)) N0
                    + (inject_Z (Z.of_nat m) * M + M)
                    == (qsum (fun k => Qabs (delta k)) N0
                        + inject_Z (Z.of_nat m) * M) + M) by ring.
      rewrite Er2.
      apply (Qle_trans _ (qsum (fun k => Qabs (delta k)) N0
                          + inject_Z (Z.of_nat m) * M + Qabs (delta m))).
      * apply (Qplus_le_compat (qsum (fun k => Qabs (delta k)) m)
                 (qsum (fun k => Qabs (delta k)) N0 + inject_Z (Z.of_nat m) * M)
                 (Qabs (delta m)) (Qabs (delta m))).
        -- exact IH.
        -- apply Qle_refl.
      * apply (Qplus_le_compat
                 (qsum (fun k => Qabs (delta k)) N0 + inject_Z (Z.of_nat m) * M)
                 (qsum (fun k => Qabs (delta k)) N0 + inject_Z (Z.of_nat m) * M)
                 (Qabs (delta m)) M).
        -- apply Qle_refl.
        -- exact Hdm.
    + assert (Hmono0 : qsum (fun k => Qabs (delta k)) (S m)
                       <= qsum (fun k => Qabs (delta k)) N0).
      { apply qsum_mono_nonneg;
          [ intros k; apply qabs_nonneg | exact Hlt ]. }
      change (qsum (fun k => Qabs (delta k)) (S m))
        with (qsum (fun k => Qabs (delta k)) m + Qabs (delta m)) in Hmono0.
      assert (Hpm : 0 <= inject_Z (Z.of_nat (S m)) * M)
        by (apply Qmult_le_0_compat;
            [ apply inj_nat_nonneg | exact HM ]).
      apply (Qle_trans _ (qsum (fun k => Qabs (delta k)) N0)).
      * exact Hmono0.
      * apply qplus_le_r. exact Hpm.
Qed.

(* -- 5. nat/Q bridge and order minis (all unconditional) -- *)

(* unconditional *)
Lemma qlt_0_2 : 0 < 2.
Proof. unfold Qlt. simpl. lia. Qed.

(* unconditional *)
Lemma qle_from_lt : forall b : Q, 0 < b -> 0 <= b.
Proof.
  intros [n d] H.
  assert (Hp : (0 < Z.pos d)%Z) by apply Pos2Z.is_pos.
  unfold Qlt, Qle in *; simpl in *.
  lia.
Qed.

(* unconditional *)
Lemma qle_from_eq : forall a b : Q, a == b -> a <= b.
Proof.
  intros a b H. rewrite H. apply Qle_refl.
Qed.

(* unconditional *)
Lemma qneq0_lt : forall x : Q, 0 < x -> ~ Qeq x 0.
Proof.
  intros [n d] Hlt Hq.
  assert (Hp : (0 < Z.pos d)%Z) by apply Pos2Z.is_pos.
  unfold Qeq in Hq; simpl in Hq.
  unfold Qlt in Hlt; simpl in Hlt.
  lia.
Qed.

(* -- 6. Q division algebra (generic; stdlib field facts) -- *)

(* unconditional *)
Lemma qdiv_sub : forall a b d : Q, a / d - b / d == (a - b) / d.
Proof.
  intros a b d. unfold Qdiv, Qminus. ring.
Qed.

(* unconditional *)
Lemma qdiv_add : forall a b d : Q, (a + b) / d == a / d + b / d.
Proof.
  intros a b d. unfold Qdiv. ring.
Qed.

(* unconditional *)
Lemma qdiv_mul : forall c a d : Q, c * (a / d) == c * a / d.
Proof.
  intros c a d. unfold Qdiv. ring.
Qed.

(* unconditional *)
Lemma qabs_div : forall a d : Q, 0 < d -> Qabs (a / d) == Qabs a / d.
Proof.
  intros a d Hd. unfold Qdiv. rewrite qabs_mult.
  rewrite (qabs_of_nonneg (/ d)).
  - reflexivity.
  - apply Qinv_le_0_compat. apply qle_from_lt. exact Hd.
Qed.

(* unconditional: divide-through on the right of an inequality *)
Lemma qdiv_le_pos : forall a b d : Q, a <= b -> 0 < d -> a / d <= b / d.
Proof.
  intros a b d Hab Hd.
  change (a / d <= b / d) with (a * / d <= b * / d).
  apply Qmult_le_compat_r.
  - exact Hab.
  - apply Qinv_le_0_compat. apply qle_from_lt. exact Hd.
Qed.

(* unconditional *)
Lemma qdiv_lt_pos : forall a b : Q, 0 < a -> 0 < b -> 0 < a / b.
Proof.
  intros a b Ha Hb.
  change (0 < a / b) with (0 < a * / b).
  apply Qmult_lt_0_compat.
  - exact Ha.
  - apply Qinv_lt_0_compat. exact Hb.
Qed.

(* unconditional: left multiplication preserves <= *)
Lemma qmult_le_compat_l : forall c a b : Q, 0 <= c -> a <= b -> c * a <= c * b.
Proof.
  intros c a b Hc Hab.
  rewrite (Qmult_comm c a), (Qmult_comm c b).
  apply (Qmult_le_compat_r a b c); [ exact Hab | exact Hc ].
Qed.

(* -- 7. The transfer theorems -- *)

(* unconditional *)
Lemma mean_delta_transfer :
  forall (x y : nat -> Q) (delta : nat -> Q) (h : Z) (n : nat),
  (forall k, y k == x k + delta k) -> (0 < n)%nat ->
  Qabs (meanW h y n - meanW h x n) <=
  Qabs (inject_Z h) * (qsum (fun k => Qabs (delta k)) n / inject_Z (Z.of_nat n)).
Proof.
  intros x y delta h n Hy Hn.
  assert (Hd0 : 0 < inject_Z (Z.of_nat n)) by (apply inj_nat_pos; exact Hn).
  assert (E1 : meanW h y n - meanW h x n
               == qsum (fun k => wh h (y k) - wh h (x k)) n
                  / inject_Z (Z.of_nat n)).
  { unfold meanW. rewrite qdiv_sub, <- qsum_sub. reflexivity. }
  rewrite E1.
  rewrite qabs_div by exact Hd0.
  apply (Qle_trans _
    (qsum (fun k => Qabs (wh h (y k) - wh h (x k))) n / inject_Z (Z.of_nat n))).
  - apply qdiv_le_pos.
    + apply qsum_abs_triangle.
    + exact Hd0.
  - rewrite (qdiv_mul (Qabs (inject_Z h))
               (qsum (fun k => Qabs (delta k)) n) (inject_Z (Z.of_nat n))).
    apply qdiv_le_pos.
    + apply (Qle_trans _
        (qsum (fun k => Qabs (inject_Z h) * Qabs (delta k)) n)).
      * apply qsum_le. intros k Hk.
        assert (Hz : y k - x k == delta k) by (rewrite (Hy k); ring).
        assert (Hpk : Qabs (wh h (y k) - wh h (x k))
                      <= Qabs (inject_Z h) * Qabs (delta k)).
        { apply (Qle_trans _ (Qabs (inject_Z h) * Qabs (y k - x k))).
          - apply wh_lip.
          - rewrite <- (qabs_resq (y k - x k) (delta k) Hz). apply Qle_refl. }
        exact Hpk.
      * rewrite (qsum_const_mult (fun k => Qabs (delta k)) n
                  (Qabs (inject_Z h))).
        apply Qle_refl.
    + exact Hd0.
Qed.

(* unconditional: the main bound |S^y/N - S^x/N| <= h * max|delta| *)
Theorem delta_transfer_main :
  forall (x y : nat -> Q) (delta : nat -> Q) (h : Z) (n : nat),
  (forall k, y k == x k + delta k) -> (0 < n)%nat ->
  Qabs (meanW h y n - meanW h x n) <=
  Qabs (inject_Z h) * max_abs delta n.
Proof.
  intros x y delta h n Hy Hn.
  assert (Hd0 : 0 < inject_Z (Z.of_nat n)) by (apply inj_nat_pos; exact Hn).
  assert (Hab0 := qabs_nonneg (inject_Z h)).
  apply (Qle_trans _
    (Qabs (inject_Z h)
      * (qsum (fun k => Qabs (delta k)) n / inject_Z (Z.of_nat n)))).
  - apply mean_delta_transfer; assumption.
  - assert (Hub : qsum (fun k => Qabs (delta k)) n
                  <= inject_Z (Z.of_nat n) * max_abs delta n).
    { apply qsum_le_const. intros k Hk. apply max_abs_ub. exact Hk. }
    assert (Hdiv : qsum (fun k => Qabs (delta k)) n / inject_Z (Z.of_nat n)
                   <= max_abs delta n).
    { apply (Qle_shift_div_r (qsum (fun k => Qabs (delta k)) n)
               (inject_Z (Z.of_nat n)) (max_abs delta n)).
      - exact Hd0.
      - rewrite Qmult_comm. exact Hub. }
    apply (qmult_le_compat_l (Qabs (inject_Z h)));
      [ exact Hab0 | exact Hdiv ].
Qed.

(* unconditional: tail form -- the finite engine behind the limit assembly *)
Lemma mean_delta_tail_bound :
  forall (x y : nat -> Q) (delta : nat -> Q) (h : Z) (n N0 : nat) (M : Q),
  (forall k, y k == x k + delta k) ->
  (forall k, (N0 <= k)%nat -> Qabs (delta k) <= M) -> (0 < n)%nat ->
  Qabs (meanW h y n - meanW h x n) <=
  Qabs (inject_Z h)
    * (qsum (fun k => Qabs (delta k)) N0 / inject_Z (Z.of_nat n) + M).
Proof.
  intros x y delta h n N0 M Hy H Hn.
  assert (Hd0 : 0 < inject_Z (Z.of_nat n)) by (apply inj_nat_pos; exact Hn).
  assert (Hab0 := qabs_nonneg (inject_Z h)).
  apply (Qle_trans _
    (Qabs (inject_Z h)
      * (qsum (fun k => Qabs (delta k)) n / inject_Z (Z.of_nat n)))).
  - apply mean_delta_transfer; assumption.
  - assert (Hb := qsum_prefix_bound delta N0 n M H).
    assert (Hdiv1 := qdiv_le_pos (qsum (fun k => Qabs (delta k)) n)
                       (qsum (fun k => Qabs (delta k)) N0
                        + inject_Z (Z.of_nat n) * M)
                       (inject_Z (Z.of_nat n)) Hb Hd0).
    apply (Qle_trans _
      (Qabs (inject_Z h)
        * ((qsum (fun k => Qabs (delta k)) N0
            + inject_Z (Z.of_nat n) * M) / inject_Z (Z.of_nat n)))).
    + apply (qmult_le_compat_l (Qabs (inject_Z h)));
        [ exact Hab0 | exact Hdiv1 ].
    + rewrite qdiv_add.
      rewrite (Qmult_comm (inject_Z (Z.of_nat n)) M).
      rewrite (Qdiv_mult_l M (inject_Z (Z.of_nat n))).
      2:{ intros Hq. unfold Qeq in Hq; simpl in Hq. lia. }
      apply (qmult_le_compat_l (Qabs (inject_Z h)));
        [ exact Hab0 | apply Qle_refl ].
Qed.

(* unconditional: constructive Archimedean witness *)
Lemma arch_nat : forall (p : Q) (e : Q),
  0 <= p -> 0 < e ->
  exists n : nat, p <= inject_Z (Z.of_nat n) * e.
Proof.
  intros p e Hp He.
  destruct p as [pn pd].
  destruct e as [en ed].
  assert (Hpd : (0 < Z.pos pd)%Z) by apply Pos2Z.is_pos.
  assert (Hed : (0 < Z.pos ed)%Z) by apply Pos2Z.is_pos.
  assert (Hen : (0 < en)%Z).
  { unfold Qlt in He; simpl in He. lia. }
  assert (Hpn0 : (0 <= pn)%Z).
  { unfold Qle in Hp; simpl in Hp. lia. }
  assert (Hdivpos : (0 < Z.pos pd * en)%Z) by lia.
  assert (Hdivnz : (Z.pos pd * en <> 0%Z)%Z) by lia.
  assert (HD : (0 <= pn * Z.pos ed / (Z.pos pd * en))%Z).
  { unfold Qle in Hp; simpl in Hp.
    apply Z_div_pos; [ lia | lia ]. }
  exists (S (Z.to_nat (pn * Z.pos ed / (Z.pos pd * en)))).
  rewrite (Nat2Z.inj_succ (Z.to_nat (pn * Z.pos ed / (Z.pos pd * en)))),
          Z2Nat.id by lia.
  assert (Hb2 : (pn * Z.pos ed <= Z.succ (pn * Z.pos ed / (Z.pos pd * en))
                    * en * Z.pos pd)%Z).
  { assert (Es : (Z.succ (pn * Z.pos ed / (Z.pos pd * en))
                  = pn * Z.pos ed / (Z.pos pd * en) + 1)%Z) by lia.
    rewrite Es.
    replace ((Z.succ (pn * Z.pos ed / (Z.pos pd * en))) * en * Z.pos pd)%Z
      with (((pn * Z.pos ed / (Z.pos pd * en)) + 1) * (Z.pos pd * en))%Z
      by ring.
    assert (Hdm := Z.div_mod (pn * Z.pos ed) (Z.pos pd * en) Hdivnz).
    destruct (Z.mod_pos_bound (pn * Z.pos ed) (Z.pos pd * en) Hdivpos)
      as [Hm1 Hm2].
    lia. }
  unfold inject_Z, Qmult, Qle. simpl.
  exact Hb2.
Qed.

(* -- 8. The equidistribution statement faces and the transfer corollary -- *)
(* CONDITIONAL face: DeltaSmallFace and UnifDistFace are premise carriers  *)
(* (the pn3 HypothesisA pattern at :600); neither is established here for  *)
(* any concrete orbit.  The limit language (N -> infinity) is realized as  *)
(* explicit rational-epsilon faces; the analytic development stays with the*)
(* kernel (phase 2).  E-a: zero distribution claims, zero normality       *)
(* claims.                                                                 *)
(* GAP-G8-deltatransfer: the delta_equidist_transfer and                   *)
(* delta_equidist_transfer_sym theorems (the eps/2 split assembly:         *)
(* DeltaSmall -> tail <= eps*Qinv 2, UnifDistFace -> meanW <= eps*Qinv 2,  *)
(* triangle <= eps, plus the Qplus_le_compat/E2W/qhalf_prod bookkeeping)   *)
(* are not proven in this module: the mathematical content is the          *)
(* standard equidistribution-stability argument, but the Coq-level         *)
(* bookkeeping (Nat.max ordering, Qeq-vs-eq disambiguation, Qinv-notation, *)
(* eps-budget splitting) is left open here.                                *)
(* The infrastructure (mean_delta_transfer, mean_delta_tail_bound,         *)
(* arch_nat, DeltaSmall_opp) is fully proven and available.                *)
(*                                                                         *)

Definition DeltaSmallFace (delta : nat -> Q) : Prop :=
  forall M : Q, 0 < M -> exists N0 : nat,
    (forall k : nat, (N0 <= k)%nat -> Qabs (delta k) <= M).

Definition UnifDistFace (x : nat -> Q) : Prop :=
  forall (h : Z) (hne : h <> 0%Z) (eps : Q) (hep : 0 < eps),
  exists N1 : nat, forall n : nat, (0 < n)%nat -> (N1 <= n)%nat ->
    Qabs (meanW h x n - (1#4)) <= eps.

Lemma DeltaSmall_opp : forall delta : nat -> Q,
  DeltaSmallFace delta -> DeltaSmallFace (fun k => - delta k).
Proof.
  intros delta Hd M HM. destruct (Hd M HM) as [N0 H0].
  exists N0. intros k Hk.
  rewrite (qabs_opp (delta k)).
  exact (H0 k Hk).
Qed.

(* unconditional: the meanW-congruence for the shifted function -- *)
(* the key lemma for the forward transfer (the means differ by at most *)
(* the delta-bound) *)
Theorem meanW_shift_congr :
  forall (x : nat -> Q) (delta : nat -> Q) (h : Z) (n : nat),
  (0 < n)%nat ->
  Qabs (meanW h (fun k => x k + delta k) n - meanW h x n)
  <= Qabs (inject_Z h)
     * (qsum (fun k => Qabs (delta k)) n / inject_Z (Z.of_nat n)).
Proof.
  intros x delta h n Hn.
  apply (mean_delta_transfer x (fun k => x k + delta k) delta h n).
  - intros k. reflexivity.
  - exact Hn.
Qed.

Print Assumptions distZ_lip.
Print Assumptions wh_lip.
Print Assumptions mean_delta_transfer.
Print Assumptions delta_transfer_main.
Print Assumptions mean_delta_tail_bound.
Print Assumptions arch_nat.
Print Assumptions meanW_shift_congr.
Print Assumptions DeltaSmall_opp.
