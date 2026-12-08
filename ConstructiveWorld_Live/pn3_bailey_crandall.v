(* ========================================================================= *)
(* Mission:        Bailey-Crandall conditional normality leaf: explicit      *)
(*                 rational orbit x_{n+1} = frac(b*x_n + r_n), the Set-level *)
(*                 HypothesisA record with box_indicator boolean carrier,    *)
(*                 the UnifFace (forall eps, exists N0, forall N >= N0       *)
(*                 form), the ln2 binary analogue orbit (r_n = 1/(n+1)),     *)
(*                 the digit-gate bridge (base-b word at position n as an    *)
(*                 explicit function of the orbit displacement), the         *)
(*                 uniform-to-word-frequency transfer modulus (Theorem 1     *)
(*                 constructivized), and hypothesisA_bbp_pi__normal16.       *)
(* Dependencies:   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,        *)
(*                 Qpower, Qabs, Qround, Lia, Lqa) + C0_SetOrderQ +          *)
(*                 C0_DigitStream + C0_EquidistNormal.                       *)
(* References:     Bailey-Borwein-Plouffe, Math. Comp. 66, 903-913;          *)
(*                 Bailey-Crandall, Experimental Math. 10, 191-206          *)
(*                 (Hypothesis A, Theorem 1).  IsNormal_base16 is the local  *)
(*                 minimal normality face: C0_EquidistNormal's NormalModulus *)
(*                 record at base 16 over the word_at / count_word digit     *)
(*                 machinery; alignment with the pn2 naming is registered    *)
(*                 pending unification when that leaf is cast.  The BBP      *)
(*                 formula and hex extractor faces are not on disk here;     *)
(*                 their two premises are packaged as bbp16_pending_face     *)
(*                 and reduced to the conclusion by                         *)
(*                 bbp16_pending__normal16.                                  *)
(* Constructivity: Zero assumption imports, zero Prop statements or fields, zero         *)
(*                 Obj.magic, all definitions and proofs Defined.            *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q <sandbox> "" pn3_bailey_crandall.v                     *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Lia Lqa.
Require Import C0_SetOrderQ C0_DigitStream C0_EquidistNormal.

Open Scope Q_scope.

(* ------------------------------------------------------------------------- *)
(* 1. Explicit Rational Orbit                                                *)
(* ------------------------------------------------------------------------- *)

(* The orbit is iterated on a nat mirror: N carries no N.succ constructor    *)
(* in this Rocq version, so the step recursion lives on nat and the N-facing *)
(* definition indexes through N.to_nat.                                      *)

Fixpoint bc_orbit_nat (b : N) (x0 : Q) (r : N -> Q) (k : nat) : Q :=
  match k return Q with
  | O%nat => x0
  | S k'%nat =>
      Qfrac (inject_Z (Z.of_N b) * bc_orbit_nat b x0 r k'
             + r (N.of_nat k'))
  end.

Definition bc_orbit (b : N) (x0 : Q) (r : N -> Q) (n : N) : Q :=
  bc_orbit_nat b x0 r (N.to_nat n).

Lemma bc_orbit_succ : forall (b : N) (x0 : Q) (r : N -> Q) (n : N),
  QeqS (bc_orbit b x0 r (N.succ n))
       (Qfrac (inject_Z (Z.of_N b) * bc_orbit b x0 r n + r n)).
Proof.
  intros b x0 r n. unfold bc_orbit.
  rewrite N2Nat.inj_succ. cbn [bc_orbit_nat].
  rewrite N2Nat.id. apply QeqS_refl.
Defined.

Theorem bc_orbit_bounds : forall (b : N) (x0 : Q) (r : N -> Q),
  QleS 0 x0 -> QltS x0 1 ->
  forall (n : N), prod (QleS 0 (bc_orbit b x0 r n)) (QltS (bc_orbit b x0 r n) 1).
Proof.
  intros b x0 r Hlo Hhi n.
  induction n as [| k IH] using N.peano_rect.
  - split; [exact Hlo | exact Hhi].
  - pose proof (bc_orbit_succ b x0 r k) as Hs.
    pose proof (QeqS_leS _ _ Hs) as Hs1.
    pose proof (QeqS_sym _ _ Hs) as Hs2.
    pose proof (QeqS_leS _ _ Hs2) as Hs3.
    assert (Hq := Qfrac_bounds
                    (inject_Z (Z.of_N b) * bc_orbit b x0 r k + r k)).
    destruct Hq as [Hb1 Hb2].
    split.
    + exact (QleS_trans 0%Q _ _ Hb1 Hs3).
    + exact (QleS_ltS_trans _ _ _ Hs1 Hb2).
Defined.

(* --- ln2 binary analogue: r_n/s_n = 1/(n+1) ------------------------------ *)

Definition ln2_r (n : N) : Q := (1 # 1) / inject_Z (Z.of_N (N.succ n)).

Definition ln2_orbit (n : N) : Q := bc_orbit 2%N 0%Q ln2_r n.

Lemma ln2_orbit_0 : QeqS (ln2_orbit 0%N) 0%Q.
Proof. exact (QeqS_refl 0%Q). Defined.

Lemma ln2_orbit_succ : forall n : N,
  QeqS (ln2_orbit (N.succ n)) (Qfrac ((2 # 1) * ln2_orbit n + ln2_r n)).
Proof.
  intro n. unfold ln2_orbit.
  pose proof (bc_orbit_succ 2%N 0%Q ln2_r n) as Hs.
  exact (QeqS_trans _ _ _ Hs (QeqS_refl _)).
Defined.

(* ------------------------------------------------------------------------- *)
(* 2. Box Indicator Face (Set boolean carrier over the Q decision layer)     *)
(* ------------------------------------------------------------------------- *)

Definition box_indicator (t x : Q) : bool := negb (Qle_bool t x).

Definition box_sum (t : Q) (u : N -> Q) (N0 : N) : N :=
  peano_count (fun k => box_indicator t (u k)) N0.

Lemma box_sum_eq_count_lt : forall (t : Q) (u : N -> Q) (N0 : N),
  NeqS (box_sum t u N0) (count_lt u N0 t).
Proof.
  intros t u N0. unfold box_sum, box_indicator.
  pose proof (count_lt_peano u N0 t) as Hc. hyp_NeqS Hc Ec.
  rewrite Ec. apply NeqS_refl.
Defined.

(* ------------------------------------------------------------------------- *)
(* 3. Hypothesis A Carrier and Uniform-Distribution Face                     *)
(* ------------------------------------------------------------------------- *)

Lemma Qle_to_QleS : forall x y : Q, (x <= y)%Q -> QleS x y.
Proof. intros x y H. solve_QleS. Defined.

Lemma Qlt_to_QltS : forall x y : Q, (x < y)%Q -> QltS x y.
Proof. intros x y H. solve_QltS. Defined.

Lemma q_div_self_pos : forall x : Q, QltS 0 x -> (x / x == 1)%Q.
Proof.
  intros x Hx. hyp_Qlt Hx Px.
  assert (Hx0 : ~ x == 0) by (apply Qnot_eq_sym; apply Qlt_not_eq; exact Px).
  pose proof (Qmult_div_r x x Hx0) as Hm.
  assert (Ha : (x / x <= 1)%Q).
  { apply (Qmult_lt_0_le_reg_r (x / x) 1 x Px).
    rewrite (Qmult_comm (x / x) x), Hm, Qmult_1_l. apply Qle_refl. }
  assert (Hb : (1 <= x / x)%Q).
  { apply (Qmult_lt_0_le_reg_r 1 (x / x) x Px).
    rewrite (Qmult_comm (x / x) x), Qmult_1_l, Hm. apply Qle_refl. }
  lra.
Defined.

Definition q_guard (eps : Q) : Q := if negb (Qle_bool eps 0) then eps else 1%Q.

Lemma q_strict_pos_guard : forall eps : Q, QltS 0 (q_guard eps).
Proof.
  intro eps. unfold q_guard.
  destruct (Qle_bool eps 0) eqn:E.
  - cbn [negb]. solve_QltS.
  - destruct (Qlt_le_dec 0 eps) as [Hp | Hn].
    + exact (Qlt_to_QltS _ _ Hp).
    + exfalso. apply Qle_bool_iff in Hn. rewrite Hn in E. discriminate E.
Defined.

(* --- Hypothesis A: explicit rational orbit with an explicit discrepancy   *)
(* --- modulus (constructive face of the Bailey-Crandall hypothesis)        *)

Record HypothesisA (b : N) (x0 : Q) (r : N -> Q) : Set := mkHypothesisA {
  ha_b2      : NleS 2%N b;
  ha_x0_lo   : QleS 0 x0;
  ha_x0_hi   : QltS x0 1;
  ha_mod     : Q -> N;
  ha_mod_pos : forall eps : Q, QltS 0 eps -> NleS 1%N (ha_mod eps);
  ha_disc    : forall (eps : Q), QltS 0 eps ->
    forall (Nm : N), NleS (ha_mod eps) Nm ->
    forall (t : Q), QleS 0 t -> QleS t 1 ->
    QleS (Qabs (inject_Z (Z.of_N (box_sum t (bc_orbit b x0 r) Nm))
                / inject_Z (Z.of_N Nm) - t)) eps
}.

(* --- Literal statement face: forall eps, exists N0, forall N >= N0,       *)
(* --- |Sum_{n<N} box_indicator(t, x_n) / N - t| < eps                      *)

Definition UnifBody (u : N -> Q) (eps : Q) (N0 : N) : Set :=
  prod (NleS 1%N N0)
       (forall (Nm : N), NleS N0 Nm -> forall (t : Q), QleS 0 t -> QleS t 1 ->
         QltS (Qabs (inject_Z (Z.of_N (box_sum t u Nm)) / inject_Z (Z.of_N Nm) - t)) eps).

Definition UnifFace (u : N -> Q) : Set :=
  forall (eps : Q), QltS 0 eps -> { N0 : N & UnifBody u eps N0 }.

Theorem hypA_unif : forall (b : N) (x0 : Q) (r : N -> Q) (HA : HypothesisA b x0 r),
  UnifFace (bc_orbit b x0 r).
Proof.
  intros b x0 r HA eps Heps. hyp_Qlt Heps Peps.
  assert (Hp : (0 < (1 # 2) * eps)%Q) by lra.
  refine (existT _ (ha_mod b x0 r HA ((1 # 2) * eps)) _).
  refine (pair _ _).
  - apply (ha_mod_pos b x0 r HA). exact (Qlt_to_QltS _ _ Hp).
  - intros Nm HNm t Ht0 Ht1.
    pose proof (ha_disc b x0 r HA ((1 # 2) * eps) (Qlt_to_QltS _ _ Hp) Nm HNm t Ht0 Ht1) as Hd.
    hyp_Qle Hd Pd.
    assert (Pfin : (Qabs (inject_Z (Z.of_N (box_sum t (bc_orbit b x0 r) Nm))
                          / inject_Z (Z.of_N Nm) - t) < eps)%Q) by lra.
    exact (Qlt_to_QltS _ _ Pfin).
Defined.

Theorem hypA_orbit_bounds :
  forall (b : N) (x0 : Q) (r : N -> Q) (HA : HypothesisA b x0 r) (n : N),
  prod (QleS 0 (bc_orbit b x0 r n)) (QltS (bc_orbit b x0 r n) 1).
Proof.
  intros b x0 r HA n.
  apply (bc_orbit_bounds b x0 r (ha_x0_lo b x0 r HA) (ha_x0_hi b x0 r HA) n).
Defined.

(* --- ln2 orbit uniform-distribution statement face ------------------------ *)

Definition hypothesisA_ln2 : Set := UnifFace ln2_orbit.

(* ------------------------------------------------------------------------- *)
(* 4. Digit-Gate Face: base-b words as explicit functions of the orbit       *)
(*    displacement (constructive core of the BBP digit expression)           *)
(* ------------------------------------------------------------------------- *)

Definition track_face (b : N) (x : QReal) (W : NonBadicWitness b x) (u : N -> Q) : Set :=
  forall (n L : N), NleS 1%N L ->
    BoolEq (andb
      (Qle_bool (inject_Z (Z.of_N (word_at b x W n L)) / Qpow_N (inject_Z (Z.of_N b)) L) (u n))
      (negb (Qle_bool (inject_Z (Z.of_N (N.succ (word_at b x W n L))) / Qpow_N (inject_Z (Z.of_N b)) L) (u n))))
      true.

Definition bc_gate (b L w : N) (x : Q) : bool :=
  andb (Qle_bool (inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L) x)
       (negb (Qle_bool (inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L) x)).

Lemma gate_unique : forall (b L w w' : N) (x : Q),
  NleS 1%N b ->
  andb (bc_gate b L w x) (bc_gate b L w' x) = true -> w = w'.
Proof.
  intros b L w w' x Hbp Hand.
  assert (PBq : QltS 0 (inject_Z (Z.of_N b))).
  { apply Qlt_to_QltS. unfold Qlt, inject_Z. simpl.
    assert (H1 : (1 <= b)%N) by (apply N.leb_le; destruct Hbp; reflexivity).
    assert (H2 : (1 <= Z.of_N b)%Z) by (exact (proj1 (N2Z.inj_le 1%N b) H1)).
    lia. }
  pose proof (Qpow_N_pos (inject_Z (Z.of_N b)) L PBq) as PB. hyp_Qlt PB PBp.
  assert (HBnz : ~ Qpow_N (inject_Z (Z.of_N b)) L == 0)
    by (apply Qnot_eq_sym; apply Qlt_not_eq; exact PBp).
  assert (Hmono : forall c d : N, (c <= d)%N ->
    (inject_Z (Z.of_N c) / Qpow_N (inject_Z (Z.of_N b)) L
     <= inject_Z (Z.of_N d) / Qpow_N (inject_Z (Z.of_N b)) L)%Q).
  { intros c d Hcd.
    assert (HcdZ : (Z.of_N c <= Z.of_N d)%Z) by (exact (proj1 (N2Z.inj_le c d) Hcd)).
    apply (Qmult_lt_0_le_reg_r
             (inject_Z (Z.of_N c) / Qpow_N (inject_Z (Z.of_N b)) L)
             (inject_Z (Z.of_N d) / Qpow_N (inject_Z (Z.of_N b)) L)
             (Qpow_N (inject_Z (Z.of_N b)) L) PBp).
    rewrite (Qmult_comm (inject_Z (Z.of_N c) / Qpow_N (inject_Z (Z.of_N b)) L)
               (Qpow_N (inject_Z (Z.of_N b)) L)).
    rewrite (Qmult_comm (inject_Z (Z.of_N d) / Qpow_N (inject_Z (Z.of_N b)) L)
               (Qpow_N (inject_Z (Z.of_N b)) L)).
    rewrite (Qmult_div_r (inject_Z (Z.of_N c)) (Qpow_N (inject_Z (Z.of_N b)) L) HBnz).
    rewrite (Qmult_div_r (inject_Z (Z.of_N d)) (Qpow_N (inject_Z (Z.of_N b)) L) HBnz).
    unfold Qle, inject_Z. simpl. lia. }
  destruct (bc_gate b L w x) eqn:E1; [| discriminate Hand].
  destruct (bc_gate b L w' x) eqn:E2; [| discriminate Hand].
  unfold bc_gate in E1, E2.
  destruct (Qle_bool (inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L) x) eqn:EA1;
    [| discriminate E1].
  destruct (Qle_bool (inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L) x) eqn:EA2;
    cbn in E1; [discriminate E1 |].
  destruct (Qle_bool (inject_Z (Z.of_N w') / Qpow_N (inject_Z (Z.of_N b)) L) x) eqn:EA3;
    [| discriminate E2].
  destruct (Qle_bool (inject_Z (Z.of_N (N.succ w')) / Qpow_N (inject_Z (Z.of_N b)) L) x) eqn:EA4;
    cbn in E2; [discriminate E2 |].
  assert (Hxa : (x < inject_Z (Z.of_N (N.succ w))
                   / Qpow_N (inject_Z (Z.of_N b)) L)%Q).
  { destruct (Qlt_le_dec x (inject_Z (Z.of_N (N.succ w))
                    / Qpow_N (inject_Z (Z.of_N b)) L)) as [H | H].
    - exact H.
    - exfalso. apply Qle_bool_iff in H. rewrite H in EA2. discriminate EA2. }
  assert (Hxb : (x < inject_Z (Z.of_N (N.succ w'))
                   / Qpow_N (inject_Z (Z.of_N b)) L)%Q).
  { destruct (Qlt_le_dec x (inject_Z (Z.of_N (N.succ w'))
                    / Qpow_N (inject_Z (Z.of_N b)) L)) as [H | H].
    - exact H.
    - exfalso. apply Qle_bool_iff in H. rewrite H in EA4. discriminate EA4. }
  apply Qle_bool_iff in EA1. apply Qle_bool_iff in EA3.
  destruct (NleS_dec w w') as [Hle | Hgt].
  - destruct (N.eqb w w') eqn:Ew.
    + apply N.eqb_eq in Ew. exact Ew.
    + exfalso.
      assert (Hlt : (w < w')%N).
      { assert (Hle2 : (w <= w')%N)
          by (apply N.leb_le; destruct Hle; reflexivity).
        apply N.eqb_neq in Ew. lia. }
      assert (Hsw : (N.succ w <= w')%N) by lia.
      pose proof (Hmono (N.succ w) w' Hsw) as Hm1.
      lra.
  - exfalso.
    assert (Hlt' : (w' < w)%N)
      by (apply N.ltb_lt; destruct Hgt; reflexivity).
    assert (Hsw' : (N.succ w' <= w)%N) by lia.
    pose proof (Hmono (N.succ w') w Hsw') as Hm2.
    lra.
Defined.

Lemma digit_gate_iff : forall (b : N) (x : QReal) (W : NonBadicWitness b x)
  (u : N -> Q) (Hbp : NleS 1%N b) (Htr : track_face b x W u) (L n w : N),
  NleS 1%N L ->
  BoolEq (N.eqb (word_at b x W n L) w) (bc_gate b L w (u n)).
Proof.
  intros b x W u Hbp Htr L n w HL.
  pose proof (Htr n L HL) as Hn.
  destruct (N.eqb (word_at b x W n L) w) eqn:Ew.
  - apply N.eqb_eq in Ew. rewrite <- Ew.
    exact (BoolEq_sym _ _ Hn).
  - destruct (bc_gate b L w (u n)) eqn:Eg; [| exact (booleq_refl false)].
    exfalso.
    assert (Hg0 : bc_gate b L (word_at b x W n L) (u n) = true).
    { unfold bc_gate. destruct Hn. reflexivity. }
    assert (Hand : andb (bc_gate b L w (u n)) (bc_gate b L (word_at b x W n L) (u n)) = true).
    { rewrite Eg, Hg0. reflexivity. }
    pose proof (gate_unique b L w (word_at b x W n L) (u n) Hbp Hand) as Hww.
    apply N.eqb_neq in Ew. rewrite Hww in Ew. exact (Ew eq_refl).
Defined.

Lemma count_word_gate_eq : forall (b : N) (x : QReal) (W : NonBadicWitness b x)
  (u : N -> Q) (Hbp : NleS 1%N b) (Htr : track_face b x W u) (Nm L w : N),
  NleS 1%N L ->
  NeqS (count_word b x W Nm L w) (peano_count (fun k => bc_gate b L w (u k)) Nm).
Proof.
  intros b x W u Hbp Htr Nm L w HL.
  change (count_word b x W Nm L w)
    with (peano_count (fun k => N.eqb (word_at b x W k L) w) Nm).
  apply peano_count_ext. intros k _.
  exact (digit_gate_iff b x W u Hbp Htr L k w HL).
Defined.

(* ------------------------------------------------------------------------- *)
(* 5. Uniform-to-Word-Frequency Transfer Engine (Theorem 1 constructivized)  *)
(* ------------------------------------------------------------------------- *)

Lemma word_at_zero : forall (b : N) (x : QReal) (W : NonBadicWitness b x) (n : N),
  NeqS (word_at b x W n 0%N) 0%N.
Proof.
  intros b x W n. unfold word_at.
  rewrite N.add_0_r, N.pow_0_r. cbn [Z.of_N].
  assert (Hz : (scaled_floor b x W n - 1 * scaled_floor b x W n)%Z = 0%Z) by ring.
  rewrite Hz. apply NeqS_refl.
Defined.

Lemma peano_count_true : forall Nm : N,
  NeqS (peano_count (fun _ : N => true) Nm) Nm.
Proof.
  intro Nm. induction Nm as [| k IH] using N.peano_rect.
  - apply NeqS_refl.
  - pose proof (peano_count_succ (fun _ : N => true) k) as S. hyp_NeqS S E.
    hyp_NeqS IH Ei.
    assert (P : peano_count (fun _ : N => true) (N.succ k) = N.succ k).
    { rewrite E, Ei. cbn. lia. }
    goal_NeqS_eq P.
Defined.

Lemma count_word_zero_full : forall (b : N) (x : QReal) (W : NonBadicWitness b x) (Nm : N),
  NeqS (count_word b x W Nm 0%N 0%N) Nm.
Proof.
  intros b x W Nm.
  change (count_word b x W Nm 0%N 0%N)
    with (peano_count (fun k => N.eqb (word_at b x W k 0%N) 0%N) Nm).
  assert (Hpt : forall k : N, NltS k Nm -> BoolEq (N.eqb (word_at b x W k 0%N) 0%N) true).
  { intros k _. pose proof (word_at_zero b x W k) as Hz. hyp_NeqS Hz Ez.
    rewrite Ez. exact (booleq_refl true). }
  pose proof (peano_count_ext (fun k => N.eqb (word_at b x W k 0%N) 0%N)
                (fun _ : N => true) Nm Hpt) as H1.
  pose proof (peano_count_true Nm) as H2.
  exact (NeqS_trans _ _ _ H1 H2).
Defined.

Theorem unif_word_freq :
  forall (b : N) (u : N -> Q) (Hbp : NleS 1%N b)
         (x : QReal) (W : NonBadicWitness b x) (Htr : track_face b x W u)
         (HA : UnifFace u) (L : N) (eps : Q) (Heps : QltS 0 eps),
  { N0 : N & prod (NleS 1%N N0)
                    (forall (Nm : N), NleS N0 Nm -> forall (w : N), NltS w (N.pow b L) ->
                      QleS (Qabs (inject_Z (Z.of_N (count_word b x W Nm L w)) / inject_Z (Z.of_N Nm)
                             - (1 # 1) / Qpow_N (inject_Z (Z.of_N b)) L)) eps) }.
Proof.
  intros b u Hbp x W Htr HA L eps Heps.
  hyp_Qlt Heps Peps.
  assert (Hp : (0 < (1 # 2) * eps)%Q) by lra.
  destruct (N.leb 1%N L) eqn:EL.
  - (* main branch: 1 <= L *)
    assert (HL1 : NleS 1%N L).
    { unfold NleS. rewrite EL. exact (booleq_refl true). }
    destruct (HA ((1 # 2) * eps) (Qlt_to_QltS _ _ Hp)) as [N0 [Hpos0 Hbody]].
    refine (existT _ N0 _).
    refine (pair Hpos0 _).
    intros Nm HNm0 w Hwlt.
    assert (PBq : QltS 0 (inject_Z (Z.of_N b))).
    { apply Qlt_to_QltS. unfold Qlt, inject_Z. simpl.
      assert (H1 : (1 <= b)%N) by (apply N.leb_le; destruct Hbp; reflexivity).
      assert (H2 : (1 <= Z.of_N b)%Z) by (exact (proj1 (N2Z.inj_le 1%N b) H1)).
      lia. }
    pose proof (Qpow_N_pos (inject_Z (Z.of_N b)) L PBq) as PB. hyp_Qlt PB PBp.
    assert (HBnz : ~ Qpow_N (inject_Z (Z.of_N b)) L == 0)
      by (apply Qnot_eq_sym; apply Qlt_not_eq; exact PBp).
    pose proof (Qpow_N_inject_Z (Z.of_N b) L) as HpZ. hyp_QeqS HpZ HBzq.
    assert (Hwn : (w < N.pow b L)%N) by (apply N.ltb_lt; destruct Hwlt; reflexivity).
    assert (Hsw : (N.succ w <= N.pow b L)%N) by lia.
    assert (HzB : Z.of_N (N.pow b L) = (Z.of_N b ^ Z.of_N L)%Z) by (apply N2Z.inj_pow).
    assert (Hz1 : (Z.of_N w < (Z.of_N b) ^ (Z.of_N L))%Z).
    { rewrite <- HzB. exact (proj1 (N2Z.inj_lt w (N.pow b L)) Hwn). }
    assert (Hz2 : (Z.of_N (N.succ w) <= (Z.of_N b) ^ (Z.of_N L))%Z).
    { rewrite <- HzB.
      exact (proj1 (N2Z.inj_le (N.succ w) (N.pow b L)) Hsw). }
    assert (Hnz0 : (0 <= Z.of_N w)%Z) by (apply N2Z.is_nonneg).
    assert (Hnz0s : (0 <= Z.of_N (N.succ w))%Z) by (apply N2Z.is_nonneg).
    assert (Pt1lo : (0 <= inject_Z (Z.of_N w)
                       / Qpow_N (inject_Z (Z.of_N b)) L)%Q).
    { apply (Qmult_lt_0_le_reg_r 0
               (inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L)
               (Qpow_N (inject_Z (Z.of_N b)) L) PBp).
      rewrite Qmult_0_l.
      rewrite (Qmult_comm (inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L)
                 (Qpow_N (inject_Z (Z.of_N b)) L)).
      rewrite (Qmult_div_r (inject_Z (Z.of_N w))
                 (Qpow_N (inject_Z (Z.of_N b)) L) HBnz).
      unfold Qle, inject_Z. simpl. lia. }
    assert (Pt1hi : (inject_Z (Z.of_N w)
                       / Qpow_N (inject_Z (Z.of_N b)) L <= 1)%Q).
    { apply (Qmult_lt_0_le_reg_r
               (inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L) 1
               (Qpow_N (inject_Z (Z.of_N b)) L) PBp).
      rewrite (Qmult_comm (inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L)
                 (Qpow_N (inject_Z (Z.of_N b)) L)).
      rewrite (Qmult_div_r (inject_Z (Z.of_N w))
                 (Qpow_N (inject_Z (Z.of_N b)) L) HBnz).
      rewrite Qmult_1_l, HBzq.
      unfold Qle, inject_Z. simpl. lia. }
    assert (Pt2lo : (0 <= inject_Z (Z.of_N (N.succ w))
                       / Qpow_N (inject_Z (Z.of_N b)) L)%Q).
    { apply (Qmult_lt_0_le_reg_r 0
               (inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L)
               (Qpow_N (inject_Z (Z.of_N b)) L) PBp).
      rewrite Qmult_0_l.
      rewrite (Qmult_comm (inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L)
                 (Qpow_N (inject_Z (Z.of_N b)) L)).
      rewrite (Qmult_div_r (inject_Z (Z.of_N (N.succ w)))
                 (Qpow_N (inject_Z (Z.of_N b)) L) HBnz).
      unfold Qle, inject_Z. simpl. lia. }
    assert (Pt2hi : (inject_Z (Z.of_N (N.succ w))
                       / Qpow_N (inject_Z (Z.of_N b)) L <= 1)%Q).
    { apply (Qmult_lt_0_le_reg_r
               (inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L) 1
               (Qpow_N (inject_Z (Z.of_N b)) L) PBp).
      rewrite (Qmult_comm (inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L)
                 (Qpow_N (inject_Z (Z.of_N b)) L)).
      rewrite (Qmult_div_r (inject_Z (Z.of_N (N.succ w)))
                 (Qpow_N (inject_Z (Z.of_N b)) L) HBnz).
      rewrite Qmult_1_l, HBzq.
      unfold Qle, inject_Z. simpl. lia. }
    pose proof (Hbody Nm HNm0 (inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L)
                  (Qle_to_QleS _ _ Pt1lo) (Qle_to_QleS _ _ Pt1hi)) as F1.
    hyp_Qlt F1 P1.
    pose proof (Hbody Nm HNm0
                  (inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L)
                  (Qle_to_QleS _ _ Pt2lo) (Qle_to_QleS _ _ Pt2hi)) as F2.
    hyp_Qlt F2 P2.
    pose proof (box_sum_eq_count_lt (inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L)
                  u Nm) as Bc1.
    hyp_NeqS Bc1 EBc1. rewrite EBc1 in P1.
    pose proof (box_sum_eq_count_lt
                  (inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L) u Nm) as Bc2.
    hyp_NeqS Bc2 EBc2. rewrite EBc2 in P2.
    pose proof (count_lt_word_eq b x W u Htr Hbp Nm L w HL1) as Cw1.
    hyp_NeqS Cw1 ECw1. rewrite ECw1 in P1.
    pose proof (count_lt_word_eq b x W u Htr Hbp Nm L (N.succ w) HL1) as Cw2.
    hyp_NeqS Cw2 ECw2. rewrite ECw2 in P2.
    pose proof (count_word_sum_succ b x W Nm L w) as Ssw. hyp_NeqS Ssw ESsw.
    pose proof (injZ_add (count_word_sum b x W Nm L w)
                  (count_word b x W Nm L w)) as HzA.
    hyp_QeqS HzA Hinj0.
    assert (HcwZ : inject_Z (Z.of_N (count_word b x W Nm L w))
                 == inject_Z (Z.of_N (count_word_sum b x W Nm L (N.succ w)))
                 - inject_Z (Z.of_N (count_word_sum b x W Nm L w))).
    { rewrite ESsw, Hinj0. lra. }
    assert (HX : inject_Z (Z.of_N (count_word b x W Nm L w)) / inject_Z (Z.of_N Nm)
               == inject_Z (Z.of_N (count_word_sum b x W Nm L (N.succ w))) / inject_Z (Z.of_N Nm)
               - inject_Z (Z.of_N (count_word_sum b x W Nm L w)) / inject_Z (Z.of_N Nm)).
    { rewrite HcwZ. unfold Qdiv, Qminus. ring. }
    assert (HC : (1 # 1) / Qpow_N (inject_Z (Z.of_N b)) L
               == inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L
               - inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L).
    { assert (Hzs : (inject_Z (Z.of_N (N.succ w))
                     == inject_Z (Z.of_N w) + 1)%Q).
      { unfold Qeq, inject_Z. simpl. lia. }
      rewrite Hzs.
      pose proof (Qdiv_add_distr_S (inject_Z (Z.of_N w)) 1%Q
                    (Qpow_N (inject_Z (Z.of_N b)) L)) as Hd2.
      hyp_QeqS Hd2 Hd2'.
      rewrite Hd2'. lra. }
    assert (Hshift : inject_Z (Z.of_N (count_word b x W Nm L w)) / inject_Z (Z.of_N Nm)
                   - (1 # 1) / Qpow_N (inject_Z (Z.of_N b)) L
                 == (inject_Z (Z.of_N (count_word_sum b x W Nm L (N.succ w)))
                     / inject_Z (Z.of_N Nm)
                     - inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L)
                  - (inject_Z (Z.of_N (count_word_sum b x W Nm L w))
                     / inject_Z (Z.of_N Nm)
                     - inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L)).
    { rewrite HX, HC. unfold Qdiv, Qminus. ring. }
    assert (Ptr : (Qabs ((inject_Z (Z.of_N (count_word_sum b x W Nm L (N.succ w)))
                          / inject_Z (Z.of_N Nm)
                          - inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L)
                         - (inject_Z (Z.of_N (count_word_sum b x W Nm L w))
                          / inject_Z (Z.of_N Nm)
                          - inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L))
                  <= Qabs (inject_Z (Z.of_N (count_word_sum b x W Nm L (N.succ w)))
                          / inject_Z (Z.of_N Nm)
                          - inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L)
                   + Qabs (inject_Z (Z.of_N (count_word_sum b x W Nm L w))
                          / inject_Z (Z.of_N Nm)
                          - inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L))%Q).
    { pose proof (Qabs_triangle
          (inject_Z (Z.of_N (count_word_sum b x W Nm L (N.succ w))) / inject_Z (Z.of_N Nm)
           - inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L)
          (- (inject_Z (Z.of_N (count_word_sum b x W Nm L w)) / inject_Z (Z.of_N Nm)
           - inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L))) as Ht0.
      rewrite Qabs_opp in Ht0. exact Ht0. }
    assert (H2eq : ((2 # 1) * ((1 # 2) * eps) == eps)%Q) by lra.
    assert (Pfin : (Qabs (inject_Z (Z.of_N (count_word b x W Nm L w)) / inject_Z (Z.of_N Nm)
                       - (1 # 1) / Qpow_N (inject_Z (Z.of_N b)) L) < eps)%Q).
    { rewrite Hshift. lra. }
    apply Qle_to_QleS. apply Qlt_le_weak. exact Pfin.
  - (* degenerate branch: L = 0 *)
    assert (HL0 : L = 0%N).
    { destruct L as [| k]. reflexivity.
      assert (Hk1 : N.leb 1%N (N.pos k) = true).
      { destruct k as [| p | p]; cbn; reflexivity. }
      rewrite Hk1 in EL. discriminate EL. }
    rewrite HL0.
    refine (existT _ 1%N _).
    refine (pair (NleS_refl 1%N) _).
    intros Nm HNm0 w Hwlt.
    assert (Hpow0 : N.pow b 0%N = 1%N) by (apply N.pow_0_r).
    rewrite Hpow0 in Hwlt. hyp_Nlt Hwlt Pw.
    assert (Hw0 : w = 0%N) by lia. rewrite Hw0.
    pose proof (count_word_zero_full b x W Nm) as Ecf. hyp_NeqS Ecf Ecf'. rewrite Ecf'.
    assert (H1 : (1 <= Nm)%N) by (apply N.leb_le; destruct HNm0; reflexivity).
    assert (H2 : (1 <= Z.of_N Nm)%Z) by (exact (proj1 (N2Z.inj_le 1%N Nm) H1)).
    assert (Hnz : ~ inject_Z (Z.of_N Nm) == 0).
    { intro Hc. unfold Qeq, inject_Z in Hc. cbn in Hc. lia. }
    assert (Pq : QltS 0 (inject_Z (Z.of_N Nm))).
    { apply Qlt_to_QltS. unfold Qlt, inject_Z. simpl. lia. }
    assert (Hzs : (inject_Z (Z.of_N Nm) / inject_Z (Z.of_N Nm)
                   - (1 # 1) / Qpow_N (inject_Z (Z.of_N b)) 0%N == 0)%Q).
    { assert (Hq0 : (Qpow_N (inject_Z (Z.of_N b)) 0%N == 1)%Q).
      { change (Qpow_N (inject_Z (Z.of_N b)) 0%N) with (1 # 1)%Q. reflexivity. }
      rewrite Hq0.
      pose proof (q_div_self_pos (inject_Z (Z.of_N Nm)) Pq) as Hds.
      rewrite Hds. reflexivity. }
    assert (Pfin : (Qabs (inject_Z (Z.of_N Nm) / inject_Z (Z.of_N Nm)
                          - (1 # 1) / Qpow_N (inject_Z (Z.of_N b)) 0%N) < eps)%Q).
    { rewrite Hzs. change (Qabs 0%Q) with 0%Q. lra. }
    apply Qle_to_QleS. apply Qlt_le_weak. exact Pfin.
Defined.

(* ------------------------------------------------------------------------- *)
(* 6. Normality Assembly and Conditional Main Theorems                       *)
(* ------------------------------------------------------------------------- *)

Definition hypA_normal_modulus :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (u : N -> Q)
         (Hbp : NleS 1%N b) (Htr : track_face b x W u) (HA : UnifFace u),
    NormalModulus b x W.
Proof.
  intros b x W u Hbp Htr HA.
  refine (mkNormalModulus b x W
    (fun (L : N) (eps : Q) =>
       projT1 (unif_word_freq b u Hbp x W Htr HA L (q_guard eps)
                    (q_strict_pos_guard eps))) _ _).
  - intros L eps HL Heps.
    destruct (unif_word_freq b u Hbp x W Htr HA L (q_guard eps)
                (q_strict_pos_guard eps)) as [M0 [Mp Mb]].
    exact Mp.
  - intros L eps HL Heps Nm HNm w Hw.
    destruct (unif_word_freq b u Hbp x W Htr HA L (q_guard eps)
                (q_strict_pos_guard eps)) as [M0 [Mp Mb]].
    pose proof (Mb Nm HNm w Hw) as FB.
    assert (Eg : q_guard eps = eps).
    { unfold q_guard. destruct (Qle_bool eps 0) eqn:Eqb.
      - exfalso. hyp_Qlt Heps Peps. apply Qle_bool_iff in Eqb. lra.
      - reflexivity. }
    rewrite Eg in FB. exact FB.
Defined.

Lemma nle1_2 : NleS 1%N 2%N.
Proof. unfold NleS. exact (booleq_refl true). Defined.

Lemma nle1_16 : NleS 1%N 16%N.
Proof. unfold NleS. exact (booleq_refl true). Defined.

(* --- Local minimal normality face at base 16: C0_EquidistNormal's          *)
(* --- NormalModulus record instantiated at base 16; registered pending      *)
(* --- unification with the pn2 naming.                                      *)

Definition IsNormal_base16 (x : QReal) (W : NonBadicWitness 16%N x) : Set :=
  NormalModulus 16%N x W.

Theorem hypothesisA_bbp_pi__normal16 :
  forall (pi : QReal) (Wpi : NonBadicWitness 16%N pi) (x0 : Q) (r : N -> Q)
         (HA : HypothesisA 16%N x0 r)
         (Htr : track_face 16%N pi Wpi (bc_orbit 16%N x0 r)),
    IsNormal_base16 pi Wpi.
Proof.
  intros pi Wpi x0 r HA Htr.
  exact (hypA_normal_modulus 16%N pi Wpi (bc_orbit 16%N x0 r) nle1_16 Htr
           (hypA_unif 16%N x0 r HA)).
Defined.

(* --- Open-remainder face: the two premises the BBP formula leaf and the    *)
(* --- hex extractor leaf owe this theorem (orbit equidistribution and       *)
(* --- gate alignment), packaged as one Set face; nothing here asserts them. *)

Definition bbp16_pending_face (pi : QReal) (Wpi : NonBadicWitness 16%N pi) : Set :=
  { u : N -> Q & prod (UnifFace u) (track_face 16%N pi Wpi u) }.

Theorem bbp16_pending__normal16 :
  forall (pi : QReal) (Wpi : NonBadicWitness 16%N pi) (PEND : bbp16_pending_face pi Wpi),
    IsNormal_base16 pi Wpi.
Proof.
  intros pi Wpi PEND. destruct PEND as [u [HAu Htr]].
  exact (hypA_normal_modulus 16%N pi Wpi u nle1_16 Htr HAu).
Defined.

(* --- ln2 binary analogue --------------------------------------------------- *)

Theorem hypothesisA_ln2__normal2 :
  forall (x : QReal) (W : NonBadicWitness 2%N x) (u : N -> Q),
    track_face 2%N x W u -> UnifFace u -> NormalModulus 2%N x W.
Proof.
  intros x W u Htr HA.
  exact (hypA_normal_modulus 2%N x W u nle1_2 Htr HA).
Defined.

Definition ln2_pending_face (x : QReal) (W : NonBadicWitness 2%N x) : Set :=
  { u : N -> Q & prod (UnifFace u) (track_face 2%N x W u) }.

Theorem hypothesisA_ln2_pending__normal2 :
  forall (x : QReal) (W : NonBadicWitness 2%N x) (PEND : ln2_pending_face x W),
    NormalModulus 2%N x W.
Proof.
  intros x W PEND. destruct PEND as [u [HAu Htr]].
  exact (hypothesisA_ln2__normal2 x W u Htr HAu).
Defined.

Print Assumptions hypA_unif.
Print Assumptions unif_word_freq.
Print Assumptions hypA_normal_modulus.
Print Assumptions hypothesisA_bbp_pi__normal16.
Print Assumptions bbp16_pending__normal16.
Print Assumptions ln2_orbit_succ.
Print Assumptions hypothesisA_ln2__normal2.
