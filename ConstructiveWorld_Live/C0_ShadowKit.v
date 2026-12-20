(* ========================================================================= *)
(* Mission. Support battery for the shadowing leaf: peano_count algebra    *)
(*   over the two cell counters, Q-level extraction helpers, ratio         *)
(*   cancellation, torus distance disjunctions, the four-case leak         *)
(*   counting lemmas and the cell mismatch strip characterization.         *)
(* Dependencies. Rocq Stdlib (Bool PArith NArith ZArith QArith Qpower      *)
(*   Qabs Qround Qminmax Lia Lqa) plus C0_SetOrderQ, C0_DigitStream,       *)
(*   C0_EquidistNormal.                                                    *)
(* References. Architecture specification, section 2.1, block V-C0-3.           *)
(* Constructivity. Premise-free; zero Prop statement faces; monadic        *)
(*   BoolEq reflection carriers; every proof ends in Defined.              *)
(* Build. coqc -native-compiler no -bytecode-compiler yes                  *)
(*   -Q <sandbox> "" C0_ShadowKit.v                                        *)
(* ========================================================================= *)
From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Qminmax Lia Lqa.
Require Export C0_SetOrderQ.
Require Export C0_DigitStream.
Require Export C0_EquidistNormal.

Open Scope Q_scope.


Open Scope Q_scope.

(* Q-order to QleS-carrier bridge: Qle is definitionally Qle_bool = true,
   so the Set-carrier face follows by elimination on the boolean.  Named
   lemma (not a tactic) because consumers apply it in term position. *)
Lemma Qle_QleS : forall x y : Q, Qle x y -> QleS x y.
Proof.
  intros x y H.
  unfold QleS.
  destruct (Qle_bool x y) eqn:Eqb.
  - exact (booleq_refl true).
  - exfalso.
    apply (proj2 (Qle_bool_iff x y)) in H.
    rewrite Eqb in H.
    discriminate.
Qed.

(* ------------------------------------------------------------------------ *)
(* Section 1. peano_count battery over the two cell counters.               *)
(* ------------------------------------------------------------------------ *)

(* A boolean predicate counts at most the horizon length. *)
Lemma pc_le_N0 : forall (f : N -> bool) (N0 : N), NleS (peano_count f N0) N0.
Proof. intros f N0. induction N0 as [| k IH] using N.peano_rect.
  - reflexivity.
  - pose proof (peano_count_succ f k) as S. hyp_NeqS S E. rewrite E. hyp_Nle IH Hi.
    destruct (f k); apply Nle_le_NleS; lia. Defined.

(* The prefix segment strictly below the cut counts at most the cut,      *)
(* stated with the exact running minimum.                                 *)
Lemma pc_ltb_le : forall (M N0 : N),
  NleS (peano_count (fun k => N.ltb k M) N0) (N.min N0 M).
Proof. intros M N0. induction N0 as [| k IH] using N.peano_rect.
  - change (peano_count (fun k => N.ltb k M) 0%N) with 0%N.
    rewrite N.min_0_l. apply Nle_le_NleS. lia.
  - pose proof (peano_count_succ (fun k => N.ltb k M) k) as S. cbv beta in S.
    hyp_NeqS S E. rewrite E. hyp_Nle IH Hi. destruct (N.ltb k M) eqn:Eb.
    + assert (Hlt : (k < M)%N) by (apply N.ltb_lt; exact Eb).
      assert (Hmin1 : N.min k M = k) by lia.
      assert (Hmin2 : N.min (N.succ k) M = N.succ k) by lia.
      rewrite Hmin1 in Hi. rewrite Hmin2. apply Nle_le_NleS. lia.
    + assert (Hge : (M <= k)%N) by (apply N.ltb_ge; exact Eb).
      assert (Hmin1 : N.min k M = M) by lia.
      assert (Hmin2 : N.min (N.succ k) M = M) by lia.
      rewrite Hmin1 in Hi. rewrite Hmin2. apply Nle_le_NleS. lia. Defined.

(* The tally of b1 is at most the tally of b2 plus the disagreement tally. *)
Lemma pc_le_add_diff : forall (b1 b2 : N -> bool) (N0 : N),
  NleS (peano_count b1 N0)
       ((peano_count b2 N0 + peano_count (fun k => andb (b1 k) (negb (b2 k))) N0)%N).
Proof. intros b1 b2 N0. induction N0 as [| k IH] using N.peano_rect.
  - reflexivity.
  - pose proof (peano_count_succ b1 k) as S1. hyp_NeqS S1 E1.
    pose proof (peano_count_succ b2 k) as S2. hyp_NeqS S2 E2.
    pose proof (peano_count_succ (fun k => andb (b1 k) (negb (b2 k))) k) as S3.
    cbv beta in S3. hyp_NeqS S3 E3. hyp_Nle IH Hi. rewrite E1, E2, E3.
    destruct (b1 k); destruct (b2 k); cbn [andb negb];
      apply Nle_le_NleS; lia. Defined.

(* An everywhere-false predicate counts zero. *)
Lemma pc_false_zero : forall (f : N -> bool) (N0 : N),
  (forall k : N, f k = false) -> peano_count f N0 = 0%N.
Proof. intros f N0 Hf. induction N0 as [| k IH] using N.peano_rect.
  - reflexivity.
  - unfold peano_count in *. rewrite N.peano_rect_succ. cbn beta.
    rewrite IH, (Hf k). reflexivity. Defined.

(* Pointwise implication transfers the tally. *)
Lemma pc_mono_imp : forall (b1 b2 : N -> bool) (N0 : N),
  (forall k : N, andb (b1 k) (negb (b2 k)) = false) ->
  NleS (peano_count b1 N0) (peano_count b2 N0).
Proof. intros b1 b2 N0 H. pose proof (pc_le_add_diff b1 b2 N0) as D. hyp_Nle D Hd.
  assert (Ez : peano_count (fun k => andb (b1 k) (negb (b2 k))) N0 = 0%N)
    by (apply pc_false_zero; exact H).
  rewrite Ez, N.add_0_r in Hd. exact (Nle_le_NleS _ _ Hd). Defined.

(* A disjunction counts at most the sum of its branches. *)
Lemma pc_orb_le : forall (b1 b2 : N -> bool) (N0 : N),
  NleS (peano_count (fun k => orb (b1 k) (b2 k)) N0)
       ((peano_count b1 N0 + peano_count b2 N0)%N).
Proof. intros b1 b2 N0.
  pose proof (pc_le_add_diff (fun k => orb (b1 k) (b2 k)) b1 N0) as D1. hyp_Nle D1 Hd1.
  assert (Himp : forall k : N,
    andb (andb (orb (b1 k) (b2 k)) (negb (b1 k))) (negb (b2 k)) = false).
  { intro k. destruct (b1 k); destruct (b2 k); reflexivity. }
  assert (Hd2 : NleS (peano_count (fun k => andb (orb (b1 k) (b2 k)) (negb (b1 k))) N0)
                     (peano_count b2 N0))
    by (apply pc_mono_imp; exact Himp).
  hyp_Nle Hd2 Hd2p. apply Nle_le_NleS. lia. Defined.

(* Complement pair: the non-strict test and the strict test split the cells. *)
Lemma pc_compl : forall (u : N -> Q) (t : Q) (N0 : N),
  NeqS ((peano_count (fun k => Qle_bool t (u k)) N0 + count_lt u N0 t)%N) N0.
Proof. intros u t N0.
  change (count_lt u N0 t) with (peano_count (fun k => negb (Qle_bool t (u k))) N0).
  induction N0 as [| k IH] using N.peano_rect.
  - reflexivity.
  - pose proof (peano_count_succ (fun k => Qle_bool t (u k)) k) as S1. hyp_NeqS S1 E1.
    pose proof (peano_count_succ (fun k => negb (Qle_bool t (u k))) k) as S2.
    hyp_NeqS S2 E2. hyp_NeqS IH Ei.
    set (A := peano_count (fun k => Qle_bool t (u k)) k) in *.
    set (B := peano_count (fun k => negb (Qle_bool t (u k))) k) in *.
    rewrite E1, E2.
    destruct (Qle_bool t (u k)) eqn:Eb; cbn [negb].
    + assert (Hs : ((A + 1 + (B + 0))%N = (A + B)%N + 1)%N) by lia.
      rewrite Hs, Ei. unfold NeqS. replace (k + 1)%N with (N.succ k) by lia.
      rewrite N.eqb_refl. exact (booleq_refl true).
    + assert (Hs : ((A + 0 + (B + 1))%N = (A + B)%N + 1)%N) by lia.
      rewrite Hs, Ei. unfold NeqS. replace (k + 1)%N with (N.succ k) by lia.
      rewrite N.eqb_refl. exact (booleq_refl true). Defined.

(* A failing non-strict test is a strict inequality. *)
Lemma qle_false_lt : forall x y : Q, Qle_bool x y = false -> (y < x)%Q.
Proof. intros x y E. destruct (Qlt_le_dec y x) as [H|H]; [exact H|].
  apply Qle_bool_iff in H. rewrite H in E. discriminate. Defined.

(* Cell interval identity: the in-band tally plus the left tail equals the  *)
(* right tail, for a <= c.                                                 *)
Lemma cnt_interval_id : forall (u : N -> Q) (a c : Q) (N0 : N), (a <= c)%Q ->
  NeqS ((peano_count (fun k => andb (Qle_bool a (u k)) (negb (Qle_bool c (u k)))) N0
        + count_lt u N0 a)%N) (count_lt u N0 c).
Proof. intros u a c N0 Hac.
  change (count_lt u N0 a) with (peano_count (fun k => negb (Qle_bool a (u k))) N0).
  change (count_lt u N0 c) with (peano_count (fun k => negb (Qle_bool c (u k))) N0).
  induction N0 as [| k IH] using N.peano_rect.
  - reflexivity.
  - pose proof (peano_count_succ
      (fun k => andb (Qle_bool a (u k)) (negb (Qle_bool c (u k)))) k) as S1.
    cbv beta in S1. hyp_NeqS S1 E1.
    pose proof (peano_count_succ (fun k => negb (Qle_bool a (u k))) k) as S2.
    hyp_NeqS S2 E2.
    pose proof (peano_count_succ (fun k => negb (Qle_bool c (u k))) k) as S3.
    hyp_NeqS S3 E3. hyp_NeqS IH Ei.
    set (A := peano_count
      (fun k => andb (Qle_bool a (u k)) (negb (Qle_bool c (u k)))) k) in *.
    set (B := peano_count (fun k => negb (Qle_bool a (u k))) k) in *.
    set (C := peano_count (fun k => negb (Qle_bool c (u k))) k) in *.
    rewrite E1, E2, E3.
    destruct (Qle_bool a (u k)) eqn:Ea; destruct (Qle_bool c (u k)) eqn:Ec; cbn [andb negb].
    + assert (Hs : ((A + 0 + (B + 0))%N = (A + B)%N + 0)%N) by lia.
      rewrite Hs, Ei. unfold NeqS. rewrite N.eqb_refl. exact (booleq_refl true).
    + assert (Hs : ((A + 1 + (B + 0))%N = (A + B)%N + 1)%N) by lia.
      rewrite Hs, Ei. unfold NeqS. rewrite N.eqb_refl. exact (booleq_refl true).
    + exfalso. pose proof (qle_false_lt _ _ Ea) as Pa.
      apply Qle_bool_iff in Ec. lra.
    + assert (Hs : ((A + 0 + (B + 1))%N = (A + B)%N + 1)%N) by lia.
      rewrite Hs, Ei. unfold NeqS. rewrite N.eqb_refl. exact (booleq_refl true). Defined.

(* ------------------------------------------------------------------------ *)
(* Section 2. Q-level extraction helpers.                                   *)
(* ------------------------------------------------------------------------ *)

(* Q-equality congruences: right subtraction and strict order. *)
Lemma qeq_minus_r : forall x y z : Q, (x == y)%Q -> ((z - x) == (z - y))%Q.
Proof. intros x y z H. rewrite H. reflexivity. Defined.

(* Q-equality congruence for the strict Q-order. *)
Lemma qeq_lt_r : forall x y z : Q, (x == y)%Q -> (z < x)%Q -> (z < y)%Q.
Proof. intros x y z H Hlt. unfold Qlt, Qeq in *. cbn [Qnum Qden] in *.
  assert (Hdx : (0 < Z.pos (Qden x))%Z) by apply Pos2Z.is_pos.
  assert (Hdy : (0 < Z.pos (Qden y))%Z) by apply Pos2Z.is_pos.
  nia. Defined.

Lemma qlt_false : forall x y : Q, (y < x)%Q -> Qle_bool x y = false.
Proof. intros x y H. destruct (Qle_bool x y) eqn:E; [| reflexivity].
  apply Qle_bool_iff in E. destruct (Qlt_not_le y x H E). Defined.

Lemma dtor_dist_cases : forall (u v d : Q), QleS (Qdist_torus u v) d ->
  (Qabs (u - v) <= d)%Q \/ (1 - Qabs (u - v) <= d)%Q.
Proof. intros u v d H. hyp_Qle H Hd.
  unfold Qdist_torus in Hd. cbv zeta in Hd.
  destruct (Qlt_le_dec (Qabs (u - v)) (1 - Qabs (u - v))) as [Hc|Hc].
  - rewrite (Q.min_l (Qabs (u - v)) (1 - Qabs (u - v)) (Qlt_le_weak _ _ Hc)) in Hd. left; exact Hd.
  - rewrite (Q.min_r (Qabs (u - v)) (1 - Qabs (u - v)) Hc) in Hd.
    right; exact Hd. Defined.

Lemma em_sandwich : forall (u : N -> Q) (E : EquidistModulus u) (N0 : N) (t e : Q),
  QltS 0 e -> NleS (em_mod u E e) N0 -> QleS 0 t -> QleS t 1 ->
  (t - e <= inject_Z (Z.of_N (count_lt u N0 t)) / inject_Z (Z.of_N N0))%Q /\
  (inject_Z (Z.of_N (count_lt u N0 t)) / inject_Z (Z.of_N N0) <= t + e)%Q.
Proof. intros u E N0 t e He Hm Ht0 Ht1.
  pose proof (em_disc u E e He N0 Hm t Ht0 Ht1) as Hd. hyp_Qle Hd Hb.
  destruct (proj1 (Qabs_Qle_condition _ e) Hb) as [G1 G2]. split; lra. Defined.

(* A threshold at or below zero counts nothing over a nonnegative orbit. *)
Lemma count_lt_nonpos : forall (u : N -> Q) (Hu : QOrbitOk u) (t : Q) (N0 : N),
  QleS t 0 -> NeqS (count_lt u N0 t) 0%N.
Proof. intros u Hu t N0 Ht.
  change (count_lt u N0 t) with (peano_count (fun k => negb (Qle_bool t (u k))) N0).
  rewrite (pc_false_zero _ N0). reflexivity.
  intro k. pose proof (qo_ge0 u Hu k) as Hk. hyp_Qle Ht Pt0. hyp_Qle Hk Pk.
  assert (Eb : Qle_bool t (u k) = true) by (apply Qle_bool_iff; lra).
  cbn beta. rewrite Eb. reflexivity. Defined.

(* The band tally divided by the horizon equals the two tails difference.  *)
Lemma band_ratio_eq : forall (u : N -> Q) (a c : Q) (N0 : N), (a <= c)%Q ->
  (inject_Z (Z.of_N (peano_count
      (fun k => andb (Qle_bool a (u k)) (negb (Qle_bool c (u k)))) N0))
   / inject_Z (Z.of_N N0)
   == inject_Z (Z.of_N (count_lt u N0 c)) / inject_Z (Z.of_N N0)
      - inject_Z (Z.of_N (count_lt u N0 a)) / inject_Z (Z.of_N N0))%Q.
Proof. intros u a c N0 Hac.
  pose proof (cnt_interval_id u a c N0 Hac) as Hid. hyp_NeqS Hid Peid.
  pose proof (injZ_add (peano_count
      (fun k => andb (Qle_bool a (u k)) (negb (Qle_bool c (u k)))) N0)
    (count_lt u N0 a)) as Hq2. hyp_QeqS Hq2 Hq2'.
  rewrite Peid in Hq2'. rewrite Hq2'.
  pose proof (Qdiv_add_distr_S (inject_Z (Z.of_N (peano_count
      (fun k => andb (Qle_bool a (u k)) (negb (Qle_bool c (u k)))) N0)))
    (inject_Z (Z.of_N (count_lt u N0 a))) (inject_Z (Z.of_N N0))) as Hq1.
  hyp_QeqS Hq1 Hq1'. rewrite Hq1'. unfold Qdiv, Qminus. ring. Defined.

(* The clipped band width never exceeds twice the slack, for slack < 1/2.  *)
Lemma clip_width : forall x s : Q, (0 < s)%Q -> (2 * s < 1)%Q ->
  (Qmin (x + s) 1 - Qmax (x - s) 0 <= 2 * s)%Q.
Proof. intros x s Hs H2s.
  destruct (Qlt_le_dec (x + s) 1) as [Hc|Hc]; destruct (Qlt_le_dec 0 (x - s)) as [Ha|Ha].
  - rewrite (Q.min_l (x + s) 1 (Qlt_le_weak _ _ Hc)), (Q.max_l (x - s) 0 (Qlt_le_weak _ _ Ha)). lra.
  - rewrite (Q.min_l (x + s) 1 (Qlt_le_weak _ _ Hc)), (Q.max_r (x - s) 0 Ha). lra.
  - rewrite (Q.min_r (x + s) 1 Hc), (Q.max_l (x - s) 0 (Qlt_le_weak _ _ Ha)). lra.
  - rewrite (Q.min_r (x + s) 1 Hc), (Q.max_r (x - s) 0 Ha). lra. Defined.

(* A Q-equality is a Q-inequality in either direction. *)
Lemma qeq_le_r : forall x y : Q, (x == y)%Q -> (x <= y)%Q.
Proof. intros x y H. unfold Qle. unfold Qeq in H. rewrite H. lia. Defined.

(* Four ratio helpers: eliminate divisions by a positive multiplier. *)
Lemma qmul_ratio_eq : forall X Y Z : Q, (0 < Z)%Q -> (X / Z == Y / Z)%Q -> (X == Y)%Q.
Proof. intros X Y Z Hp H. assert (Hnz : (~ Z == 0)%Q) by (intro Hc; exfalso; lra).
  assert (H1 : (Z * (X / Z) == X)%Q) by (apply (Qmult_div_r X Z Hnz)).
  assert (H2 : (Z * (Y / Z) == Y)%Q) by (apply (Qmult_div_r Y Z Hnz)).
  assert (H3 : (Z * (X / Z) == Z * (Y / Z))%Q) by (rewrite H; reflexivity).
  exact (Qeq_trans _ _ _ (Qeq_sym _ _ H1) (Qeq_trans _ _ _ H3 H2)). Defined.

Lemma qdiv_le_l : forall X W Z : Q, (0 < Z)%Q -> (X / Z <= W)%Q -> (X <= W * Z)%Q.
Proof. intros X W Z Hp H. assert (Hnz : (~ Z == 0)%Q) by (intro Hc; exfalso; lra).
  pose proof (Qmult_le_compat_r (X / Z) W Z H (Qlt_le_weak _ _ Hp)) as H2.
  rewrite (Qmult_comm (X / Z) Z), (Qmult_div_r X Z Hnz) in H2. exact H2. Defined.

Lemma qdiv_ge_l : forall X W Z : Q, (0 < Z)%Q -> (W <= X / Z)%Q -> (W * Z <= X)%Q.
Proof. intros X W Z Hp H. assert (Hnz : (~ Z == 0)%Q) by (intro Hc; exfalso; lra).
  pose proof (Qmult_le_compat_r W (X / Z) Z H (Qlt_le_weak _ _ Hp)) as H2.
  rewrite (Qmult_comm (X / Z) Z), (Qmult_div_r X Z Hnz) in H2. exact H2. Defined.

Lemma qmul_le_div : forall X W Z : Q, (0 < Z)%Q -> (X <= W * Z)%Q -> (X / Z <= W)%Q.
Proof. intros X W Z Hp H. assert (Hnz : (~ Z == 0)%Q) by (intro Hc; exfalso; lra).
  assert (Hp2 : (0 <= / Z)%Q).
  { apply Qlt_le_weak. apply Qinv_lt_0_compat. exact Hp. }
  pose proof (Qmult_le_compat_r X (W * Z) (/ Z) H Hp2) as H2.
  assert (Hr : ((W * Z) * / Z == W)%Q).
  { rewrite <- (Qmult_assoc W Z (/ Z)), (Qmult_inv_r Z Hnz), Qmult_1_r. reflexivity. }
  exact (Qle_trans _ _ _ H2 (qeq_le_r _ _ Hr)). Defined.

(* Clipped band mass: the two-sided band tally over [a, c) divided by the  *)
(* horizon is bounded by the clipped width plus one tolerance unit.        *)
Lemma clip_mass : forall (u : N -> Q) (Hu : QOrbitOk u) (E : EquidistModulus u)
  (N0 : N) (a c e1 : Q), (a <= c)%Q -> (0 <= c)%Q -> (a <= 1)%Q ->
  QltS 0 e1 -> NleS (em_mod u E e1) N0 -> NleS (em_mod u E ((1 # 2) * e1)) N0 ->
  QleS (inject_Z (Z.of_N (peano_count
          (fun k => andb (Qle_bool a (u k)) (negb (Qle_bool c (u k)))) N0))
        / inject_Z (Z.of_N N0))
       (Qmin c 1 - Qmax a 0 + e1).
Proof. intros u Hu E N0 a c e1 Hac Hc0 Ha1 He1 Hm1 Hm2.
  assert (Hn01 : (1 <= N0)%N).
  { pose proof (em_mod_pos u E e1 He1) as Hp. hyp_Nle Hp Hp1. hyp_Nle Hm1 Hm11. lia. }
  assert (Pn0 : (0 < inject_Z (Z.of_N N0))%Q)
    by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
  pose proof (Qlt_not_eq _ _ Pn0) as Hnz.
  pose proof (band_ratio_eq u a c N0 Hac) as Hb.
  set (X := inject_Z (Z.of_N (peano_count
    (fun k => andb (Qle_bool a (u k)) (negb (Qle_bool c (u k)))) N0))) in *.
  set (Cq := inject_Z (Z.of_N (count_lt u N0 c))) in *.
  set (Aq := inject_Z (Z.of_N (count_lt u N0 a))) in *.
  set (Nq := inject_Z (Z.of_N N0)) in *.
  assert (Hza : forall h : (Aq == 0)%Q, (Aq / Nq == 0 / Nq)%Q).
  { intro h. rewrite h. reflexivity. }
  apply Qle_QleS.
  destruct (Qlt_le_dec 0 a) as [Hapos|Haneg]; destruct (Qlt_le_dec c 1) as [Hclt|Hcle].
  - rewrite (Q.min_l c 1 (Qlt_le_weak _ _ Hclt)), (Q.max_l a 0 (Qlt_le_weak _ _ Hapos)).
    pose proof (star_disc_to_interval u E e1 He1 N0 Hm2 a c
      (Qle_QleS _ _ (Qlt_le_weak _ _ Hapos)) (Qle_QleS _ _ Hac)
      (Qle_QleS _ _ (Qlt_le_weak _ _ Hclt))) as Hst. hyp_Qle Hst Hst2.
    destruct (proj1 (Qabs_Qle_condition _ e1) Hst2) as [G1 G2].
    fold Cq Aq Nq in G1, G2.
    assert (Hg0 : ((Cq - Aq) / Nq
                 == (Cq - Aq) / Nq - (c - a) + (c - a))%Q) by ring.
    pose proof (Qplus_le_compat _ _ _ _ G2 (Qle_refl (c - a))) as Hg2.
    pose proof (Qle_trans _ _ _ (qeq_le_r _ _ Hg0) Hg2) as Hs0.
    assert (Hr0 : (e1 + (c - a) == (c - a) + e1)%Q) by ring.
    pose proof (qdiv_le_l _ _ _ Pn0
      (Qle_trans _ _ _ Hs0 (qeq_le_r _ _ Hr0))) as Hs2.
    assert (Hz2 : (Cq / Nq - Aq / Nq == (Cq - Aq) / Nq)%Q) by (unfold Qdiv, Qminus; ring).
    pose proof (Qeq_trans _ _ _ Hb Hz2) as Hb2.
    pose proof (qmul_ratio_eq _ _ _ Pn0 Hb2) as Hb3.
    apply (qmul_le_div X (c - a + e1) Nq Pn0).
    exact (Qle_trans _ _ _ (qeq_le_r _ _ Hb3) Hs2).
  - rewrite (Q.min_r c 1 Hcle), (Q.max_l a 0 (Qlt_le_weak _ _ Hapos)).
    pose proof (em_sandwich u E N0 a e1 He1 Hm1
      (Qle_QleS _ _ (Qlt_le_weak _ _ Hapos)) (Qle_QleS _ _ Ha1)) as [Elo Ehi].
    assert (Hlo2 : ((a - e1) * Nq <= Aq)%Q)
      by (apply (qdiv_ge_l Aq (a - e1) Nq Pn0 Elo)).
    assert (Hfull : forall k : N, BoolEq (Qle_bool c (u k)) false).
    { intro k. pose proof (qo_lt1 u Hu k) as Hk. hyp_Qlt Hk Pk.
      destruct (Qle_bool c (u k)) eqn:Eb2; [| exact (booleq_refl false)].
      apply Qle_bool_iff in Eb2. assert (Pk2 : (u k < c)%Q) by lra.
      destruct (Qlt_not_le (u k) c Pk2 Eb2). }
    pose proof (count_lt_full u N0 c Hfull) as Hcf. hyp_NeqS Hcf Hcfp.
    assert (HcfpQ : (Nq == Cq)%Q) by (unfold Nq, Cq; rewrite Hcfp; reflexivity).
    rewrite <- HcfpQ in Hb.
    assert (Hz2 : (Nq / Nq - Aq / Nq == (Nq - Aq) / Nq)%Q) by (unfold Qdiv, Qminus; ring).
    pose proof (Qeq_trans _ _ _ Hb Hz2) as Hb2.
    pose proof (qmul_ratio_eq _ _ _ Pn0 Hb2) as Hb3.
    apply (qmul_le_div X (1 - a + e1) Nq Pn0).
    assert (Hr2 : (Nq - (a - e1) * Nq == (1 - a + e1) * Nq)%Q) by ring.
    assert (Hm1b : (Nq - Aq <= Nq - (a - e1) * Nq)%Q) by lra.
    exact (Qle_trans _ _ _ (qeq_le_r _ _ Hb3)
      (Qle_trans _ _ _ Hm1b (qeq_le_r _ _ Hr2))).
  - rewrite (Q.min_l c 1 (Qlt_le_weak _ _ Hclt)), (Q.max_r a 0 Haneg).
    pose proof (em_sandwich u E N0 c e1 He1 Hm1 (Qle_QleS _ _ Hc0)
      (Qle_QleS _ _ (Qlt_le_weak _ _ Hclt))) as [Elo Ehi].
    pose proof (count_lt_nonpos u Hu a N0 (Qle_QleS _ _ Haneg)) as Hca.
    hyp_NeqS Hca Hcap. assert (Hza2 : (Aq == 0)%Q) by (unfold Aq; rewrite Hcap; reflexivity).
    rewrite (Hza Hza2) in Hb.
    assert (Hz0 : (Cq / Nq - 0 / Nq == Cq / Nq)%Q) by (unfold Qdiv, Qminus; ring).
    rewrite Hz0 in Hb.
    pose proof (qmul_ratio_eq _ _ _ Pn0 Hb) as Hb3.
    assert (Hsc : (Cq <= (c + e1) * Nq)%Q)
      by (apply (qdiv_le_l Cq (c + e1) Nq Pn0 Ehi)).
    apply (qmul_le_div X (c - 0 + e1) Nq Pn0).
    assert (Hr1 : ((c + e1) * Nq == (c - 0 + e1) * Nq)%Q) by ring.
    exact (Qle_trans _ _ _ (qeq_le_r _ _ Hb3)
      (Qle_trans _ _ _ Hsc (qeq_le_r _ _ Hr1))).
  - rewrite (Q.min_r c 1 Hcle), (Q.max_r a 0 Haneg).
    pose proof (count_lt_nonpos u Hu a N0 (Qle_QleS _ _ Haneg)) as Hca.
    hyp_NeqS Hca Hcap. assert (Hza2 : (Aq == 0)%Q) by (unfold Aq; rewrite Hcap; reflexivity).
    rewrite (Hza Hza2) in Hb.
    assert (Hfull : forall k : N, BoolEq (Qle_bool c (u k)) false).
    { intro k. pose proof (qo_lt1 u Hu k) as Hk. hyp_Qlt Hk Pk.
      destruct (Qle_bool c (u k)) eqn:Eb2; [| exact (booleq_refl false)].
      apply Qle_bool_iff in Eb2. assert (Pk2 : (u k < c)%Q) by lra.
      destruct (Qlt_not_le (u k) c Pk2 Eb2). }
    pose proof (count_lt_full u N0 c Hfull) as Hcf. hyp_NeqS Hcf Hcfp.
    assert (HcfpQ : (Nq == Cq)%Q) by (unfold Nq, Cq; rewrite Hcfp; reflexivity).
    rewrite <- HcfpQ in Hb.
        assert (Hnz2 : (~ Nq == 0)%Q) by (intro Hc; exfalso; lra).
    assert (Hinv1 : (Nq / Nq == 1)%Q) by (apply (Qmult_inv_r Nq Hnz2)).
    assert (Hz1 : (1 - 0 / Nq == 1)%Q) by (unfold Qdiv, Qminus; ring).
    rewrite Hinv1, Hz1 in Hb. rewrite <- Hinv1 in Hb.
    pose proof (qmul_ratio_eq _ _ _ Pn0 Hb) as Hb3.
    assert (Hr1 : (Nq + e1 * Nq == (1 - 0 + e1) * Nq)%Q) by ring.
    hyp_Qlt He1 Pe1.
    assert (Hpe : (0 <= e1 * Nq)%Q)
      by (apply Qmult_le_0_compat; [lra | apply Qlt_le_weak; exact Pn0]).
    assert (Hfin : (Nq <= Nq + e1 * Nq)%Q) by lra.
    apply (qmul_le_div X (1 - 0 + e1) Nq Pn0).
    exact (Qle_trans _ _ _ (qeq_le_r _ _ Hb3)
      (Qle_trans _ _ _ Hfin (qeq_le_r _ _ Hr1))). Defined.
(* ------------------------------------------------------------------------ *)

(* Section 4. Torus buffer: the four-case equidistribution transfer.        *)
(* ------------------------------------------------------------------------ *)

Lemma torus_two_far : forall a b d : Q, (d < Qabs (a - b))%Q ->
  (d < 1 - Qabs (a - b))%Q -> QleS (Qdist_torus a b) d -> False.
Proof. intros a b d H1 H2 Hd. apply dtor_dist_cases in Hd. destruct Hd as [Hc|Hc]; lra. Defined.

Lemma leak_up : forall (xk yk t d : Q), QltS 0 d -> (yk < t)%Q -> (0 <= yk)%Q ->
  QleS (Qdist_torus xk yk) d ->
  BoolEq (orb (negb (Qle_bool (t + d) xk)) (Qle_bool (1 - d) xk)) true.
Proof. intros xk yk t d Hd Pyt P0 Hdist. hyp_Qlt Hd Pdp.
  destruct (Qle_bool (t + d) xk) eqn:E1; destruct (Qle_bool (1 - d) xk) eqn:E2;
    cbn [orb negb].
  - exact (booleq_refl true).
  - exfalso. apply Qle_bool_iff in E1. pose proof (qle_false_lt _ _ E2) as Px2.
    assert (Hsg : (0 <= xk - yk)%Q) by lra.
    pose proof (Qabs_pos (xk - yk) Hsg) as Hab.
    assert (Hpre : (d < xk - yk)%Q) by lra.
    assert (Hpre2 : (d < 1 - (xk - yk))%Q) by lra.
    pose proof (qeq_lt_r _ _ _ (Qeq_sym _ _ Hab) Hpre) as Ha.
    pose proof (qeq_minus_r (xk - yk) (Qabs (xk - yk)) 1 (Qeq_sym _ _ Hab)) as Hcm.
    pose proof (qeq_lt_r _ _ _ Hcm Hpre2) as Hb.
    exact (torus_two_far xk yk d Ha Hb Hdist).
  - exact (booleq_refl true).
  - exact (booleq_refl true). Defined.

Lemma leak_dn : forall (xk yk t d : Q), QltS 0 d -> (t <= yk)%Q -> (yk < 1)%Q ->
  QleS (Qdist_torus xk yk) d ->
  BoolEq (orb (negb (Qle_bool d xk)) (Qle_bool (t - d) xk)) true.
Proof. intros xk yk t d Hd Pty Py1 Hdist. hyp_Qlt Hd Pdp.
  destruct (Qle_bool d xk) eqn:E1; destruct (Qle_bool (t - d) xk) eqn:E2;
    cbn [orb negb].
  - exact (booleq_refl true).
  - exfalso. apply Qle_bool_iff in E1. pose proof (qle_false_lt _ _ E2) as Px2.
    assert (Hsg : (0 <= yk - xk)%Q) by lra.
    pose proof (Qabs_pos (yk - xk) Hsg) as Hab.
    assert (Hpre : (d < yk - xk)%Q) by lra.
    assert (Hpre2 : (d < 1 - (yk - xk))%Q) by lra.
    pose proof (qeq_lt_r _ _ _ (Qeq_sym _ _ Hab) Hpre) as Ha.
    pose proof (qeq_minus_r (yk - xk) (Qabs (yk - xk)) 1 (Qeq_sym _ _ Hab)) as Hcm.
    pose proof (qeq_lt_r _ _ _ Hcm Hpre2) as Hb.
    assert (Hdist2 : QleS (Qdist_torus yk xk) d).
    { apply QleS_trans with (Qdist_torus xk yk).
      - apply QeqS_leS. apply Qdist_torus_sym.
      - exact Hdist. }
    exact (torus_two_far yk xk d Ha Hb Hdist2).
  - exact (booleq_refl true).
  - exact (booleq_refl true). Defined.

Lemma cnt_up : forall (x y : N -> Q) (t d : Q) (N0 M : N), QltS 0 d -> QOrbitOk y ->
  (forall k : N, NleS M k -> QleS (Qdist_torus (x k) (y k)) d) ->
  NleS (count_lt y N0 t)
       ((M + (count_lt x N0 (t + d) + (N0 - count_lt x N0 (1 - d))%N)%N)%N).
Proof. intros x y t d N0 M Hd Hy Hsm. hyp_Qlt Hd Pdp.
  change (count_lt y N0 t) with
    (peano_count (fun k => negb (Qle_bool t (y k))) N0).
  pose proof (pc_le_add_diff (fun k => negb (Qle_bool t (y k)))
    (fun k => N.ltb k M) N0) as D1. hyp_Nle D1 Hd1.
  pose proof (pc_ltb_le M N0) as Plt. hyp_Nle Plt Pltp.
  pose proof (qo_ge0 y Hy) as Hy0.
  assert (Himp : forall k : N,
    andb (andb (negb (Qle_bool t (y k))) (negb (N.ltb k M)))
         (negb (orb (negb (Qle_bool (t + d) (x k))) (Qle_bool (1 - d) (x k))))
    = false).
  { intro k. destruct (Qle_bool t (y k)) eqn:Et; destruct (N.ltb k M) eqn:Hm;
      cbn [andb negb].
    - reflexivity. - reflexivity. - reflexivity.
    - destruct (Qle_bool (t + d) (x k)) eqn:Eb1;
        destruct (Qle_bool (1 - d) (x k)) eqn:Eb2; cbn [orb negb]; try reflexivity.
      exfalso.
      assert (Hk : NleS M k) by (apply Nle_le_NleS; apply N.ltb_ge; exact Hm).
      pose proof (qle_false_lt _ _ Et) as Pyt. hyp_Qle (Hy0 k) P0.
      pose proof (leak_up (x k) (y k) t d Hd Pyt P0 (Hsm k Hk)) as Hlk.
      assert (Hc : BoolEq (orb (negb (Qle_bool (t + d) (x k)))
                               (Qle_bool (1 - d) (x k))) false)
        by (rewrite Eb1, Eb2; reflexivity).
      exact (match BoolEq_false_true_empty
        (BoolEq_trans _ _ _ (BoolEq_sym _ _ Hc) Hlk) with end).
  }

  assert (Htr : NleS (peano_count
        (fun k => andb (negb (Qle_bool t (y k))) (negb (N.ltb k M))) N0)
    (peano_count (fun k => orb (negb (Qle_bool (t + d) (x k)))
                                (Qle_bool (1 - d) (x k))) N0))
    by (apply pc_mono_imp; exact Himp).
  hyp_Nle Htr Htrp.
  pose proof (pc_orb_le (fun k => negb (Qle_bool (t + d) (x k)))
    (fun k => Qle_bool (1 - d) (x k)) N0) as Orb. hyp_Nle Orb Orbp.
  change (peano_count (fun k => negb (Qle_bool (t + d) (x k))) N0)
    with (count_lt x N0 (t + d)) in Orbp |- *.
  pose proof (pc_compl x (1 - d) N0) as Pc. hyp_NeqS Pc Pce.
  assert (Hfin : NleS (peano_count
    (fun k => andb (negb (Qle_bool t (y k))) (negb (N.ltb k M))) N0)
    ((count_lt x N0 (t + d) + (N0 - count_lt x N0 (1 - d))%N)%N)).
  { apply Nle_le_NleS. lia. }
  apply Nle_le_NleS. lia. Defined.

Lemma cnt_dn : forall (x y : N -> Q) (t d : Q) (N0 M : N),
  QltS 0 d -> (d <= t - d)%Q -> QOrbitOk y ->
  (forall k : N, NleS M k -> QleS (Qdist_torus (x k) (y k)) d) ->
  NleS ((count_lt x N0 (t - d) - count_lt x N0 d)%N)
       ((count_lt y N0 t + M)%N).
Proof. intros x y t d N0 M Hd Hdd Hy Hsm. hyp_Qlt Hd Pdp.
  pose proof (cnt_interval_id x d (t - d) N0 Hdd) as Hid. hyp_NeqS Hid Hidp.
  pose proof (pc_le_add_diff
    (fun k => andb (Qle_bool d (x k)) (negb (Qle_bool (t - d) (x k))))
    (fun k => N.ltb k M) N0) as D. hyp_Nle D Dp.
  pose proof (pc_ltb_le M N0) as Plt. hyp_Nle Plt Pltp.
  pose proof (qo_lt1 y Hy) as Hy1.
  assert (Himp : forall k : N,
    andb (andb (Qle_bool d (x k))
               (andb (negb (Qle_bool (t - d) (x k))) (negb (N.ltb k M))))
         (negb (negb (Qle_bool t (y k)))) = false).
  { intro k. destruct (Qle_bool d (x k)) eqn:E1;
      destruct (Qle_bool (t - d) (x k)) eqn:E2;
      destruct (N.ltb k M) eqn:Hm;
      destruct (Qle_bool t (y k)) eqn:E3; cbn [andb negb]; try reflexivity.
    exfalso. apply Qle_bool_iff in E1. pose proof (qle_false_lt _ _ E2) as Px2.
    apply Qle_bool_iff in E3.
    assert (Hk : NleS M k) by (apply Nle_le_NleS; apply N.ltb_ge; exact Hm).
    pose proof (Hy1 k) as Py1. hyp_Qlt Py1 Py1p.
    assert (Hsg : (0 <= (y k) - (x k))%Q) by lra.
    pose proof (Qabs_pos ((y k) - (x k)) Hsg) as Hab.
    assert (Hpre : (d < (y k) - (x k))%Q) by lra.
    assert (Hpre2 : (d < 1 - ((y k) - (x k)))%Q) by lra.
    pose proof (qeq_lt_r _ _ _ (Qeq_sym _ _ Hab) Hpre) as Ha.
    pose proof (qeq_minus_r ((y k) - (x k)) (Qabs ((y k) - (x k))) 1
      (Qeq_sym _ _ Hab)) as Hcm.
    pose proof (qeq_lt_r _ _ _ Hcm Hpre2) as Hb.
    assert (Hdist2 : QleS (Qdist_torus (y k) (x k)) d).
    { apply QleS_trans with (Qdist_torus (x k) (y k)).
      - apply QeqS_leS. apply Qdist_torus_sym.
      - exact (Hsm k Hk). }
    exact (torus_two_far (y k) (x k) d Ha Hb Hdist2). }
  assert (Htr : NleS (peano_count
    (fun k => andb (Qle_bool d (x k))
                   (andb (negb (Qle_bool (t - d) (x k))) (negb (N.ltb k M)))) N0)
    (peano_count (fun k => negb (Qle_bool t (y k))) N0))
    by (apply pc_mono_imp; intro k; exact (Himp k)).
  assert (Htr2 : NleS (peano_count
    (fun k => andb (Qle_bool d (x k)) (negb (Qle_bool (t - d) (x k)))) N0)
    ((M + peano_count (fun k => negb (Qle_bool t (y k))) N0)%N)).
  { pose proof (pc_le_add_diff
      (fun k => andb (Qle_bool d (x k)) (negb (Qle_bool (t - d) (x k))))
      (fun k => N.ltb k M) N0) as D2. hyp_Nle D2 D2p.
    assert (Hsg2 : NleS (peano_count
      (fun k => andb (andb (Qle_bool d (x k)) (negb (Qle_bool (t - d) (x k))))
                     (negb (N.ltb k M))) N0)
      (peano_count (fun k => andb (Qle_bool d (x k))
                     (andb (negb (Qle_bool (t - d) (x k))) (negb (N.ltb k M)))) N0))
      by (apply pc_mono_imp; intro k;
          destruct (Qle_bool d (x k)); destruct (Qle_bool (t - d) (x k));
          destruct (N.ltb k M); cbn [andb negb]; reflexivity).
    hyp_Nle Hsg2 Hsg2p. hyp_Nle Htr Htrp.
    apply Nle_le_NleS. lia. }
  hyp_Nle Htr2 Htr2p.
  change (peano_count (fun k => negb (Qle_bool t (y k))) N0)
    with (count_lt y N0 t) in Htr2p.
  apply Nle_le_NleS. lia. Defined.

(* ------------------------------------------------------------------------ *)
(* Section 5. The closed modulus and the equidistribution transfer.         *)
(* ------------------------------------------------------------------------ *)

Lemma qplus_le_cancel_r : forall x y z : Q, (y + z <= x + z)%Q -> (y <= x)%Q.
Proof. intros x y z H. unfold Qle, Qplus in H. cbn [Qnum Qden] in H.
  unfold Qle. cbn [Qnum Qden].
  assert (Hdz : (0 < Z.pos (Qden z))%Z) by apply Pos2Z.is_pos.
  assert (Hdx : (0 < Z.pos (Qden x))%Z) by apply Pos2Z.is_pos.
  assert (Hdy : (0 < Z.pos (Qden y))%Z) by apply Pos2Z.is_pos.
  nia. Defined.

Lemma qplus_lt_compat_r : forall x y z : Q, (x < y)%Q -> (x + z < y + z)%Q.
Proof. intros x y z H.
  destruct (Qlt_le_dec (x + z) (y + z)) as [Hdone | Hge].
  - exact Hdone.
  - exfalso. apply Qlt_not_le in H.
    apply H. apply (qplus_le_cancel_r x y z Hge). Defined.

Lemma qltS_of_prop : forall x y : Q, (x < y)%Q -> QltS x y.
Proof. intros x y H. unfold QltS.
  destruct (Qle_bool y x) eqn:E; [| exact (booleq_refl true)].
  exfalso. apply Qle_bool_iff in E. lra. Defined.

Lemma qdiv_ge0 : forall X Z : Q, (0 < Z)%Q -> (0 <= X)%Q -> (0 <= X / Z)%Q.
Proof. intros X Z Hp Hx. pose proof (Qinv_lt_0_compat Z Hp) as Hi.
  pose proof (Qmult_le_0_compat X (/ Z) Hx (Qlt_le_weak _ _ Hi)) as H.
  change (X / Z) with (X * / Z). exact H. Defined.

Lemma qeq_minus_l : forall x y z : Q, (x == y)%Q -> ((x - z) == (y - z))%Q.
Proof. intros x y z H. rewrite H. reflexivity. Defined.

Lemma qmul_ge_div : forall W X Z : Q, (0 < Z)%Q -> (W * Z <= X)%Q -> (W <= X / Z)%Q.
Proof. intros W X Z Hp H. assert (Hnz : (~ Z == 0)%Q) by (intro Hc; exfalso; lra).
  assert (Hp2 : (0 <= / Z)%Q).
  { apply Qlt_le_weak. apply Qinv_lt_0_compat. exact Hp. }
  pose proof (Qmult_le_compat_r (W * Z) X (/ Z) H Hp2) as H2.
  assert (Hr : ((W * Z) * / Z == W)%Q).
  { rewrite <- (Qmult_assoc W Z (/ Z)), (Qmult_inv_r Z Hnz), Qmult_1_r. reflexivity. }
  rewrite Hr in H2. change (W <= X / Z) with (W <= X * / Z). exact H2. Defined.

Lemma injN_le : forall a b : N, (a <= b)%N ->
  (inject_Z (Z.of_N a) <= inject_Z (Z.of_N b))%Q.
Proof. intros a b H. pose proof (ZofN_le a b (Nle_le_NleS a b H)) as Hzz. hyp_Zle Hzz Hzzp.
  unfold Qle, inject_Z. cbn [Qnum Qden]. lia. Defined.

Lemma ratio_le_one : forall (u : N -> Q) (N0 : N) (t : Q), (1 <= N0)%N ->
  NleS (count_lt u N0 t) N0 ->
  QleS (inject_Z (Z.of_N (count_lt u N0 t)) / inject_Z (Z.of_N N0)) 1.
Proof. intros u N0 t HN0 Hle.
  assert (Pn0 : (0 < inject_Z (Z.of_N N0))%Q)
    by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
  hyp_Nle Hle Hlep.
  assert (H1 : (inject_Z (Z.of_N (count_lt u N0 t))
              <= (1 # 1) * inject_Z (Z.of_N N0))%Q).
  { exact (Qle_trans _ _ _ (injN_le _ _ Hlep)
      (qeq_le_r _ _ (Qeq_sym _ _ (Qmult_1_l (inject_Z (Z.of_N N0)))))). }
  apply Qle_QleS. exact (qmul_le_div _ _ _ Pn0 H1). Defined.

Lemma qminus_le_mono_r : forall w b z : Q, (w <= b)%Q -> ((z - b) <= (z - w))%Q.
Proof. intros w b z H. pose proof (Qopp_le_compat w b H) as H1.
  exact (Qplus_le_compat z z (- b) (- w) (Qle_refl z) H1). Defined.

Lemma ceil4_ratio : forall (M Z : N) (eps : Q), QltS 0 eps -> (1 <= Z)%N ->
  NleS (Qceil_ratio_N M eps) Z ->
  QleS (inject_Z (Z.of_N M) / inject_Z (Z.of_N Z)) ((1 # 4) * eps).
Proof. intros M Z eps Heps HZ Hq. hyp_Qlt Heps Peps.
  assert (Pn0 : (0 < inject_Z (Z.of_N Z))%Q)
    by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
  pose proof (Qceil_ratio_N_spec M eps Heps) as Ps. hyp_Qle Ps Psle.
  assert (Pw : (0 <= (1 # 4) * eps)%Q) by (apply Qlt_le_weak; lra).
  assert (Pw4 : (0 <= (1 # 4))%Q) by lra.
  pose proof (Qmult_le_compat_r ((4 # 1) * inject_Z (Z.of_N M))
    (inject_Z (Z.of_N (Qceil_ratio_N M eps)) * eps) (1 # 4) Psle Pw4) as Hm4.
  assert (Hr4 : (((4 # 1) * inject_Z (Z.of_N M)) * (1 # 4)
               == inject_Z (Z.of_N M))%Q) by ring.
  assert (Hc1 : (inject_Z (Z.of_N M)
              <= inject_Z (Z.of_N (Qceil_ratio_N M eps)) * eps * (1 # 4))%Q).
  { exact (Qle_trans _ _ _ (qeq_le_r _ _ (Qeq_sym _ _ Hr4)) Hm4). }
  assert (Hc2 : (inject_Z (Z.of_N (Qceil_ratio_N M eps)) * eps * (1 # 4)
              == inject_Z (Z.of_N (Qceil_ratio_N M eps)) * ((1 # 4) * eps))%Q) by ring.
  assert (Hc3 : (inject_Z (Z.of_N (Qceil_ratio_N M eps)) * ((1 # 4) * eps)
              <= inject_Z (Z.of_N Z) * ((1 # 4) * eps))%Q).
  { hyp_Nle Hq Hqp.
    exact (Qmult_le_compat_r (inject_Z (Z.of_N (Qceil_ratio_N M eps)))
      (inject_Z (Z.of_N Z)) ((1 # 4) * eps) (injN_le _ _ Hqp) Pw). }
  assert (Hcomm : (inject_Z (Z.of_N Z) * ((1 # 4) * eps)
                == ((1 # 4) * eps) * inject_Z (Z.of_N Z))%Q) by ring.
  assert (Hbig : (inject_Z (Z.of_N M) <= ((1 # 4) * eps) * inject_Z (Z.of_N Z))%Q).
  { exact (Qle_trans _ _ _ Hc1 (Qle_trans _ _ _ (qeq_le_r _ _ Hc2)
      (Qle_trans _ _ _ Hc3 (qeq_le_r _ _ Hcomm)))). }
  apply Qle_QleS. exact (qmul_le_div _ _ _ Pn0 Hbig). Defined.


(* ------------------------------------------------------------------------ *)
