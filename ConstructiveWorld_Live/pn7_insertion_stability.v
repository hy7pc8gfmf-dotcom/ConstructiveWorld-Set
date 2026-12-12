(* ========================================================================= *)
(* Mission.        Insertion stability of finite base-b digit truncation     *)
(*                 values as unconditional Q-level theorems: if two digit    *)
(*                 streams agree on a prefix of length s then their          *)
(*                 truncation values differ by at most b^-s * b/(b-1);       *)
(*                 inserting an arbitrary digit block after position s       *)
(*                 moves every truncation value by at most twice that        *)
(*                 constant; a constant run a^m block contributes at most    *)
(*                 a * b^-s * b/(b-1) on its own positions; and whenever     *)
(*                 2 * b^-M * b/(b-1) < eps, every insertion at position     *)
(*                 s >= M changes every truncation value by less than eps.   *)
(*                 Scope: finite K-parameterized truncation-value level,     *)
(*                 all K; infinite-stream limit semantics and concrete       *)
(*                 digit instances are deferred and not claimed here.        *)
(* Dependencies.   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,        *)
(*                 Qpower, Qabs, Qround, Lia), C0_SetOrderQ.                 *)
(* References.     Standard geometric-series tail bounds for base-b          *)
(*                 truncation error estimates.                               *)
(* Constructivity. Zero assumption imports, zero Prop statements or fields,  *)
(*                 pure Set order carriers (QleS/QltS/QeqS/NleS/NltS/NeqS),  *)
(*                 all proofs and definitions Defined.                       *)
(* Build.          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q . "" pn7_insertion_stability.v                         *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Lia.
Require Import C0_SetOrderQ.

Open Scope Q_scope.

(* ------------------------------------------------------------------------- *)
(* 1. Local Set-Carrier Bridge Tactics (Internal Only)                       *)
(* ------------------------------------------------------------------------- *)

Ltac pn7_hyp_Qlt H P :=
  match type of H with
  | QltS ?x ?y =>
      assert (P : x < y) by (
        let Hb := fresh "Hb" in
        assert (Hb : negb (Qle_bool y x) = true) by (destruct H; reflexivity);
        destruct (Qle_bool y x) eqn:Eq;
        [discriminate Hb |];
        destruct (Qlt_le_dec x y) as [Hlt | Hle];
        [exact Hlt |];
        apply Qle_bool_iff in Hle; rewrite Hle in Eq; discriminate Eq)
  end.

Ltac pn7_hyp_Qle H P :=
  match type of H with
  | QleS ?x ?y => assert (P : x <= y) by (apply Qle_bool_iff; destruct H; reflexivity)
  end.

Ltac pn7_hyp_Nle H P :=
  match type of H with
  | NleS ?x ?y => assert (P : (x <= y)%N) by (apply N.leb_le; destruct H; reflexivity)
  end.

Ltac pn7_hyp_Nlt H P :=
  match type of H with
  | NltS ?x ?y => assert (P : (x < y)%N) by (apply N.ltb_lt; destruct H; reflexivity)
  end.

Ltac pn7_goal_Qle P :=
  unfold QleS;
  match goal with
  | |- BoolEq (Qle_bool ?x ?y) true =>
      destruct (Qle_bool x y) eqn:Eqg;
      [exact (booleq_refl true)
      | exfalso; apply Qle_bool_iff in P; rewrite P in Eqg; discriminate Eqg]
  end.

Ltac pn7_goal_Qlt P :=
  unfold QltS;
  match goal with
  | |- BoolEq (negb (Qle_bool ?y ?x)) true =>
      destruct (Qle_bool y x) eqn:Eqg;
      [exfalso; apply Qle_bool_iff in Eqg; exact (Qlt_not_le _ _ P Eqg)
      | exact (booleq_refl true)]
  end.

Ltac pn7_goal_Qeq P :=
  unfold QeqS;
  match goal with
  | |- BoolEq (Qeq_bool ?x ?y) true =>
      destruct (Qeq_bool x y) eqn:Eqg;
      [exact (booleq_refl true)
      | exfalso; apply Qeq_eq_bool in P; rewrite P in Eqg; discriminate Eqg]
  end.

Ltac pn7_goal_Nlt P :=
  unfold NltS;
  match goal with
  | |- BoolEq (N.ltb ?x ?y) true =>
      destruct (N.ltb x y) eqn:Eqg;
      [exact (booleq_refl true)
      | exfalso; apply N.ltb_lt in P; rewrite P in Eqg; discriminate Eqg]
  end.

Lemma pn7_leb_intro : forall x y : N, (x <= y)%N -> NleS x y.
Proof.
  intros x y H.
  unfold NleS.
  destruct (N.leb x y) eqn:E.
  - exact (booleq_refl true).
  - exfalso. apply N.leb_le in H. rewrite H in E. discriminate E.
Defined.

Lemma pn7_ltb_intro : forall x y : N, (x < y)%N -> NltS x y.
Proof.
  intros x y H.
  unfold NltS.
  destruct (N.ltb x y) eqn:E.
  - exact (booleq_refl true).
  - exfalso. apply N.ltb_lt in H. rewrite H in E. discriminate E.
Defined.

(* ------------------------------------------------------------------------- *)
(* 2. Rational Carriers: Injection, Base Powers, Tail Weights                *)
(* ------------------------------------------------------------------------- *)

Definition injN (n : N) : Q := inject_Z (Z.of_N n).

Definition bpw (b n : N) : Q := inject_Z (Z.of_N (N.pow b n)).

Definition wgt (b n : N) : Q := 1 / bpw b n.

Lemma injN_nonneg : forall n : N, QleS 0 (injN n).
Proof.
  intro n.
  assert (P : 0 <= injN n).
  { unfold injN, Qle, inject_Z. simpl. lia. }
  pn7_goal_Qle P.
Defined.

Lemma injN_le_mono : forall x y : N, NleS x y -> QleS (injN x) (injN y).
Proof.
  intros x y H.
  pn7_hyp_Nle H Pxy.
  assert (P : injN x <= injN y).
  { unfold injN, Qle, inject_Z. simpl. lia. }
  pn7_goal_Qle P.
Defined.

Lemma q_zero_lt_one : QltS 0 1.
Proof.
  assert (P : 0 < 1) by (unfold Qlt; simpl; lia).
  pn7_goal_Qlt P.
Defined.

Lemma injN_ge1_pos : forall b : N, NleS 1%N b -> QltS 0 (injN b).
Proof.
  intros b H.
  exact (QltS_leS_trans _ _ _ q_zero_lt_one (injN_le_mono _ _ H)).
Defined.

Lemma injN_ge1_le : forall b : N, NleS 1%N b -> QleS 1 (injN b).
Proof.
  intros b H.
  exact (injN_le_mono _ _ H).
Defined.

Lemma q_two_nonneg : QleS 0 (2 # 1).
Proof.
  assert (P : 0 <= (2 # 1)) by (unfold Qle; simpl; lia).
  pn7_goal_Qle P.
Defined.

Lemma injN_ge1_nz : forall b : N, NleS 1%N b -> ~ injN b == 0.
Proof.
  intros b H.
  pose proof (injN_le_mono _ _ H) as Pge.
  pn7_hyp_Qle Pge Pg.
  pose proof q_zero_lt_one as H01.
  pn7_hyp_Qlt H01 P01.
  intro Hc.
  rewrite Hc in Pg.
  exact (Qlt_not_le 0 1 P01 Pg).
Defined.

Lemma bpw_ge1 : forall b n : N, NleS 2%N b -> QleS 1 (bpw b n).
Proof.
  intros b n Hb.
  pn7_hyp_Nle Hb Pb.
  assert (Hb0 : b <> 0%N) by lia.
  assert (Hp : (1 <= N.pow b n)%N).
  { pose proof (N.pow_le_mono_r b 0%N n Hb0 (N.le_0_l n)) as Hm.
    rewrite N.pow_0_r in Hm. exact Hm. }
  assert (Pq : Qle_bool 1 (inject_Z (Z.of_N (N.pow b n))) = true).
  { unfold Qle_bool, inject_Z. cbn [Qnum Qden]. apply Z.leb_le. lia. }
  unfold QleS, bpw.
  rewrite Pq.
  exact (booleq_refl true).
Defined.

Lemma bpw_pos : forall b n : N, NleS 2%N b -> QltS 0 (bpw b n).
Proof.
  intros b n Hb.
  exact (QltS_leS_trans _ _ _ q_zero_lt_one (bpw_ge1 b n Hb)).
Defined.

Lemma bpw_nz : forall b n : N, NleS 2%N b -> ~ bpw b n == 0.
Proof.
  intros b n Hb.
  pose proof (bpw_pos b n Hb) as Hp.
  pn7_hyp_Qlt Hp Pp.
  intro Hc.
  rewrite Hc in Pp.
  assert (Hle : 0 <= 0) by (apply Qle_refl).
  exact (Qlt_not_le 0 0 Pp Hle).
Defined.

Lemma bpw_mono :
  forall (b M s : N), NleS 2%N b -> NleS M s -> QleS (bpw b M) (bpw b s).
Proof.
  intros b M s Hb HM.
  pn7_hyp_Nle Hb Pb.
  assert (Hb0 : b <> 0%N) by lia.
  pn7_hyp_Nle HM PM.
  assert (Hp : NleS (N.pow b M) (N.pow b s)).
  { apply pn7_leb_intro.
    apply N.pow_le_mono_r; [exact Hb0 | exact PM]. }
  pose proof (injN_le_mono _ _ Hp) as Pz.
  exact Pz.
Defined.

(* ------------------------------------------------------------------------- *)
(* 3. Q Division Calculus                                                    *)
(* ------------------------------------------------------------------------- *)

Lemma div_mul_one : forall x y : Q, x / y == x * (1 / y).
Proof.
  intros x y.
  assert (P : x / y == x * (1 / y)).
  { unfold Qdiv. rewrite Qmult_1_l. reflexivity. }
  exact P.
Defined.

Lemma div_sub : forall x y c : Q, QeqS (x / c - y / c) ((x - y) / c).
Proof.
  intros x y c.
  assert (P : x / c - y / c == (x - y) / c).
  { unfold Qdiv. ring. }
  pn7_goal_Qeq P.
Defined.

Lemma abs_div : forall q c : Q, QltS 0 c -> QeqS (Qabs (q / c)) (Qabs q / c).
Proof.
  intros q c H.
  pn7_hyp_Qlt H Hc.
  pose proof (Qinv_lt_0_compat c Hc) as Hci.
  destruct (Qlt_le_dec 0 q) as [Hq | Hq].
  - assert (Pq : 0 < q / c).
    { unfold Qdiv.
      pose proof (Qmult_lt_compat_r 0 q (Qinv c) Hci Hq) as Hlt.
      rewrite Qmult_0_l in Hlt. exact Hlt. }
    assert (Hb1 : Qabs (q / c) == q / c) by (apply Qabs_pos; apply Qlt_le_weak; exact Pq).
    assert (Hb2 : Qabs q == q) by (apply Qabs_pos; apply Qlt_le_weak; exact Hq).
    assert (P : Qabs (q / c) == Qabs q / c) by (rewrite Hb1, Hb2; reflexivity).
    pn7_goal_Qeq P.
  - destruct (Qeq_dec q 0) as [Hq0 | Hq0].
    + assert (P : Qabs (q / c) == Qabs q / c).
      { unfold Qdiv.
        rewrite Hq0, Qmult_0_l, (Qabs_pos 0 (Qle_refl 0)), Qmult_0_l. reflexivity. }
      pn7_goal_Qeq P.
    + assert (Hqlt : q < 0).
      { destruct (Qlt_le_dec q 0) as [HqL | HqG].
        - exact HqL.
        - exfalso. apply Hq0. apply Qle_antisym; [exact Hq | exact HqG]. }
      assert (Hprod : q * Qinv c < 0).
      { pose proof (Qmult_lt_compat_r q 0 (Qinv c) Hci Hqlt) as Hlt.
        rewrite Qmult_0_l in Hlt. exact Hlt. }
      assert (P : Qabs (q / c) == Qabs q / c).
      { unfold Qdiv.
        rewrite (Qabs_neg (q * Qinv c)) by exact (Qlt_le_weak _ _ Hprod).
        rewrite (Qabs_neg q) by exact (Qlt_le_weak _ _ Hqlt).
        ring. }
      pn7_goal_Qeq P.
Defined.

Lemma digit_diff_abs :
  forall (b x y : N), NltS x b -> NltS y b ->
    QleS (Qabs (injN x - injN y)) (injN (b - 1)%N).
Proof.
  intros b x y Hx Hy.
  pn7_hyp_Nlt Hx Px.
  pn7_hyp_Nlt Hy Py.
  assert (Hxb : (x <= b - 1)%N) by lia.
  assert (Hyb : (y <= b - 1)%N) by lia.
  assert (Pxb : QleS (injN x) (injN (b - 1)%N)).
  { apply injN_le_mono. apply pn7_leb_intro. exact Hxb. }
  assert (Pyb : QleS (injN y) (injN (b - 1)%N)).
  { apply injN_le_mono. apply pn7_leb_intro. exact Hyb. }
  pn7_hyp_Qle Pxb Pxbp.
  pn7_hyp_Qle Pyb Pybp.
  pose proof (injN_nonneg x) as Pxn.
  pn7_hyp_Qle Pxn Pxnp.
  pose proof (injN_nonneg y) as Pyn.
  pn7_hyp_Qle Pyn Pynp.
  assert (P : Qabs (injN x - injN y) <= injN (b - 1)%N).
  { destruct (Qlt_le_dec (injN x) (injN y)) as [Hlt | Hle].
    - rewrite (Qabs_neg (injN x - injN y))
        by (pose proof (Qlt_le_weak _ _ Hlt) as Hlw;
            pose proof (Qplus_le_compat (injN x) (injN y)
                          (- injN y) (- injN y)
                          Hlw (Qle_refl (- injN y))) as Hle0;
            assert (Hr : injN y + - injN y == 0) by ring;
            rewrite Hr in Hle0;
            exact Hle0).
      assert (Hsw : - (injN x - injN y) == injN y + - injN x) by ring.
      rewrite Hsw.
      assert (Hup : injN y + - injN x <= injN y).
      { pose proof (Qplus_le_compat (injN y) (injN y) (- injN x) 0
                      (Qle_refl (injN y))
                      (Qopp_le_compat 0 (injN x) Pxnp)) as Hpre.
        assert (Hr0 : injN y + 0 == injN y) by ring.
        rewrite Hr0 in Hpre.
        exact Hpre. }
      exact (Qle_trans (injN y + - injN x) (injN y)
                       (injN (b - 1)%N) Hup Pybp).
    - rewrite (Qabs_pos (injN x - injN y))
        by (pose proof (Qplus_le_compat (injN y) (injN x)
                          (- injN y) (- injN y)
                          Hle (Qle_refl (- injN y))) as Hge;
            assert (Hr2 : injN y + - injN y == 0) by ring;
            rewrite Hr2 in Hge;
            exact Hge).
      pose proof (Qplus_le_compat (injN x) (injN x) (- injN y) 0
                    (Qle_refl (injN x))
                    (Qopp_le_compat 0 (injN y) Pynp)) as Hpre2.
      assert (Hr3 : injN x + 0 == injN x) by ring.
      rewrite Hr3 in Hpre2.
      exact (Qle_trans (injN x + - injN y) (injN x)
                       (injN (b - 1)%N) Hpre2 Pxbp). }
  pn7_goal_Qle P.
Defined.

Lemma qmul_eq0_l : forall x y : Q, ~ y == 0 -> x * y == 0 -> x == 0.
Proof.
  intros x y Hy Hc.
  assert (E1 : x * (y * Qinv y) == x * 1).
  { rewrite (Qmult_inv_r y Hy). reflexivity. }
  assert (E2 : x * 1 == x) by (apply Qmult_1_r).
  assert (E3 : x * (y * Qinv y) == (x * y) * Qinv y) by ring.
  assert (P : x == (x * y) * Qinv y).
  { rewrite <- E3, E1, E2. reflexivity. }
  rewrite Hc, Qmult_0_l in P.
  exact P.
Defined.

Lemma qmul_cancel_r : forall x y c : Q, ~ c == 0 -> QeqS (x * c) (y * c) -> QeqS x y.
Proof.
  intros x y c Hc H.
  assert (Hp : x * c == y * c) by (apply Qeq_bool_iff; destruct H; reflexivity).
  assert (Peq : (x * c) * (1 / c) == (y * c) * (1 / c)) by (rewrite Hp; reflexivity).
  assert (E1 : (x * c) * (1 / c) == x).
  { unfold Qdiv.
    rewrite Qmult_1_l, <- Qmult_assoc, (Qmult_inv_r c Hc).
    apply Qmult_1_r. }
  assert (E2 : (y * c) * (1 / c) == y).
  { unfold Qdiv.
    rewrite Qmult_1_l, <- Qmult_assoc, (Qmult_inv_r c Hc).
    apply Qmult_1_r. }
  assert (P : x == y) by (rewrite E1, E2 in Peq; exact Peq).
  pn7_goal_Qeq P.
Defined.

Lemma qleS_cancel_r : forall x y c : Q, QleS (x * c) (y * c) -> QltS 0 c -> QleS x y.
Proof.
  intros x y c H Hc.
  pn7_hyp_Qle H Pc.
  pn7_hyp_Qlt Hc Pcp.
  assert (P : x <= y).
  { destruct (Qlt_le_dec y x) as [Hlt | Hle].
    - exfalso.
      pose proof (Qmult_lt_compat_r y x c Pcp Hlt) as Hlt2.
      exact (Qlt_not_le (y * c) (x * c) Hlt2 Pc).
    - exact Hle. }
  pn7_goal_Qle P.
Defined.

Lemma qleS_zero_mul : forall x y : Q, QleS 0 x -> QleS 0 y -> QleS 0 (x * y).
Proof.
  intros x y Hx Hy.
  pn7_hyp_Qle Hx Px.
  pn7_hyp_Qle Hy Py.
  assert (P : 0 <= x * y).
  { pose proof (Qmult_le_compat_r 0 x y Px Py) as Hm.
    rewrite Qmult_0_l in Hm. exact Hm. }
  pn7_goal_Qle P.
Defined.

Lemma qdiv_mul_assoc_r : forall Y Z : Q, ~ Y == 0 -> 1 / Y * (Z * Y) == Z.
Proof.
  intros Y Z HY. unfold Qdiv.
  rewrite Qmult_1_l, Qmult_assoc, (Qmult_comm (Qinv Y) Z), <- Qmult_assoc,
          (Qmult_comm (Qinv Y) Y), (Qmult_inv_r Y HY).
  apply Qmult_1_r.
Defined.

Lemma qdiv_inv_eq : forall x c : Q, x * (1 / c) == x * Qinv c.
Proof.
  intros x c. unfold Qdiv. rewrite Qmult_1_l. reflexivity.
Defined.

Lemma qmul_cancel_p : forall x y c : Q, ~ c == 0 -> x * c == y * c -> x == y.
Proof.
  intros x y c Hc H.
  destruct (Qeq_dec x y) as [Heq | Hne].
  - exact Heq.
  - exfalso.
    assert (H2 : x * c * Qinv c == y * c * Qinv c).
    { rewrite H. reflexivity. }
    assert (E1 : x * c * Qinv c == x).
    { rewrite <- Qmult_assoc, (Qmult_inv_r c Hc). apply Qmult_1_r. }
    assert (E2 : y * c * Qinv c == y).
    { rewrite <- Qmult_assoc, (Qmult_inv_r c Hc). apply Qmult_1_r. }
    rewrite E1, E2 in H2.
    exact (Hne H2).
Defined.

Lemma qinv_mul_assoc_r : forall Y Z : Q, ~ Y == 0 -> Qinv Y * (Z * Y) == Z.
Proof.
  intros Y Z HY.
  rewrite Qmult_assoc, (Qmult_comm (Qinv Y) Z), <- Qmult_assoc,
          (Qmult_comm (Qinv Y) Y), (Qmult_inv_r Y HY).
  apply Qmult_1_r.
Defined.

Lemma qinv_split :
  forall X Y : Q, ~ X == 0 -> ~ Y == 0 -> QeqS (1 / (X * Y)) ((1 / X) * (1 / Y)).
Proof.
  intros X Y HX HY.
  assert (HXY : ~ (X * Y) == 0).
  { intro Hc. apply HX. exact (qmul_eq0_l X Y HY Hc). }
  assert (P : 1 / (X * Y) == 1 / X * (1 / Y)).
  { unfold Qdiv.
    rewrite !Qmult_1_l.
    assert (HXc : Qinv X * X == 1).
    { rewrite (Qmult_comm (Qinv X) X). apply (Qmult_inv_r X HX). }
    assert (HYc : Qinv Y * Y == 1).
    { rewrite (Qmult_comm (Qinv Y) Y). apply (Qmult_inv_r Y HY). }
    assert (HXYc : Qinv (X * Y) * (X * Y) == 1).
    { rewrite (Qmult_comm (Qinv (X * Y)) (X * Y)).
      apply (Qmult_inv_r (X * Y) HXY). }
    assert (H2p : Qinv X * Qinv Y * (X * Y) == 1).
    { rewrite <- (Qmult_assoc (Qinv X) (Qinv Y) (X * Y)),
              (qinv_mul_assoc_r Y X HY),
              (Qmult_comm (Qinv X) X).
      exact (Qmult_inv_r X HX). }
    assert (EP : Qinv (X * Y) * (X * Y) == Qinv X * Qinv Y * (X * Y)).
    { rewrite HXYc, <- H2p. reflexivity. }
    apply (qmul_cancel_p (Qinv (X * Y)) (Qinv X * Qinv Y) (X * Y) HXY EP). }
  pn7_goal_Qeq P.
Defined.

Lemma qinv_anti : forall A B : Q, QltS 0 A -> QleS A B -> QleS (1 / B) (1 / A).
Proof.
  intros A B HA HB.
  pn7_hyp_Qlt HA Pa.
  pn7_hyp_Qle HB Pab.
  assert (Pb : 0 < B) by exact (Qlt_le_trans _ _ _ Pa Pab).
  destruct (Qlt_le_dec A B) as [Hlt | Hle].
  - pose proof (proj1 (Qinv_lt_contravar A B Pa Pb) Hlt) as Hinv.
    assert (EB : 1 / B == Qinv B) by (unfold Qdiv; apply Qmult_1_l).
    assert (EA : 1 / A == Qinv A) by (unfold Qdiv; apply Qmult_1_l).
    assert (P : 1 / B <= 1 / A) by (rewrite EB, EA; exact (Qlt_le_weak _ _ Hinv)).
    pn7_goal_Qle P.
  - assert (Pabs : A == B) by (apply Qle_antisym; [exact Pab | exact Hle]).
    assert (P : 1 / B <= 1 / A) by (rewrite Pabs; apply Qle_refl).
    pn7_goal_Qle P.
Defined.

(* ------------------------------------------------------------------------- *)
(* 4. Base-Power, Weight, and Ratio Lemmas                                   *)
(* ------------------------------------------------------------------------- *)

Lemma bpw_add : forall (b n m : N), QeqS (bpw b (n + m)%N) (bpw b n * bpw b m).
Proof.
  intros b n m.
  assert (P : bpw b (n + m)%N == bpw b n * bpw b m).
  { unfold bpw. rewrite <- inject_Z_mult, <- N2Z.inj_mul, <- N.pow_add_r. reflexivity. }
  pn7_goal_Qeq P.
Defined.

Lemma bpw_succ : forall (b n : N), QeqS (bpw b (N.succ n)) (bpw b n * injN b).
Proof.
  intros b n.
  assert (P : bpw b (N.succ n) == bpw b n * injN b).
  { unfold bpw, injN. rewrite <- inject_Z_mult, <- N2Z.inj_mul.
    pose proof (N.pow_succ_r b n (N.le_0_l n)) as Hp.
    rewrite Hp, (N.mul_comm (N.pow b n) b). reflexivity. }
  pn7_goal_Qeq P.
Defined.

Lemma injN_add : forall x y : N, QeqS (injN (x + y)%N) (injN x + injN y).
Proof.
  intros x y.
  assert (P : injN (x + y)%N == injN x + injN y).
  { unfold injN. rewrite <- inject_Z_plus, <- N2Z.inj_add. reflexivity. }
  pn7_goal_Qeq P.
Defined.

Lemma injN_sub_eq : forall b : N, NleS 1%N b -> QeqS (injN (b - 1)%N) (injN b - 1).
Proof.
  intros b H.
  pn7_hyp_Nle H Pb.
  assert (Hb1 : (1 <= b)%N) by lia.
  assert (Hsa : ((b - 1)%N + 1%N = b)%N) by (apply N.sub_add; exact Pb).
  assert (P1 : injN 1%N == 1) by reflexivity.
  assert (P : injN (b - 1)%N == injN b - 1).
  { pose proof (injN_add (b - 1)%N 1%N) as Hia.
    assert (Hiap : injN ((b - 1)%N + 1%N) == injN (b - 1)%N + injN 1%N)
      by (apply Qeq_bool_iff; destruct Hia; reflexivity).
    rewrite Hsa in Hiap.
    rewrite P1 in Hiap.
    rewrite Hiap.
    ring. }
  pn7_goal_Qeq P.
Defined.

Lemma ratio_pos : forall b : N, NleS 2%N b -> QltS 0 (injN b / injN (b - 1)%N).
Proof.
  intros b Hb.
  pn7_hyp_Nle Hb Pb.
  assert (Hb1 : (1 <= b - 1)%N) by lia.
  assert (Hbn : (1 <= b)%N) by lia.
  assert (Hm1s : NleS 1%N (b - 1)%N) by (apply pn7_leb_intro; exact Hb1).
  assert (Hb1s : NleS 1%N b) by (apply pn7_leb_intro; exact Hbn).
  pose proof (injN_ge1_pos (b - 1)%N Hm1s) as Pmp.
  pn7_hyp_Qlt Pmp Pmpp.
  pose proof (injN_ge1_pos b Hb1s) as Pbp.
  pn7_hyp_Qlt Pbp Pbpp.
  assert (Pmic : 0 < Qinv (injN (b - 1)%N)) by (apply Qinv_lt_0_compat; exact Pmpp).
  assert (P : 0 < injN b / injN (b - 1)%N).
  { unfold Qdiv.
    pose proof (Qmult_lt_compat_r 0 (injN b) (Qinv (injN (b - 1)%N)) Pmic Pbpp) as Hlt.
    rewrite Qmult_0_l in Hlt. exact Hlt. }
  pn7_goal_Qlt P.
Defined.

Lemma ratio_ge1 : forall b : N, NleS 2%N b -> QleS 1 (injN b / injN (b - 1)%N).
Proof.
  intros b Hb.
  pn7_hyp_Nle Hb Pb.
  assert (Hb1 : (1 <= b - 1)%N) by lia.
  assert (Hbs : (b - 1 <= b)%N) by lia.
  assert (Hm1s : NleS 1%N (b - 1)%N) by (apply pn7_leb_intro; exact Hb1).
  assert (Hbss : NleS (b - 1)%N b) by (apply pn7_leb_intro; exact Hbs).
  pose proof (injN_ge1_pos (b - 1)%N Hm1s) as Pmp.
  pose proof (injN_le_mono _ _ Hbss) as Pge2.
  pn7_hyp_Qle Pge2 Pg2.
  pn7_hyp_Qlt Pmp Pmpp.
  assert (Hm0 : ~ injN (b - 1)%N == 0).
  { intro Hc.
    rewrite Hc in Pmpp.
    exfalso.
    apply (Qlt_not_le 0 0 Pmpp).
    apply Qle_refl. }
  assert (Hqr : injN (b - 1)%N * (injN b / injN (b - 1)%N) == injN b).
  { apply Qmult_div_r. exact Hm0. }
  assert (P1m : 1 * injN (b - 1)%N
                <= (injN b / injN (b - 1)%N) * injN (b - 1)%N).
  { assert (P : injN (b - 1)%N <= injN (b - 1)%N * (injN b / injN (b - 1)%N))
      by (rewrite Hqr; exact Pg2).
    rewrite Qmult_1_l, (Qmult_comm (injN b / injN (b - 1)%N) (injN (b - 1)%N)).
    exact P. }
  assert (PS : QleS (1 * injN (b - 1)%N)
                    ((injN b / injN (b - 1)%N) * injN (b - 1)%N))
    by pn7_goal_Qle P1m.
  exact (qleS_cancel_r 1 (injN b / injN (b - 1)%N) (injN (b - 1)%N) PS Pmp).
Defined.

Lemma wgt_pos : forall b n : N, NleS 2%N b -> QltS 0 (wgt b n).
Proof.
  intros b n Hb.
  assert (P : 0 < wgt b n).
  { unfold wgt, Qdiv.
    pose proof (bpw_pos b n Hb) as Hp.
    pn7_hyp_Qlt Hp Pbp.
    rewrite Qmult_1_l.
    apply Qinv_lt_0_compat. exact Pbp. }
  pn7_goal_Qlt P.
Defined.

Lemma wgt_le_one : forall b n : N, NleS 2%N b -> QleS (wgt b n) 1.
Proof.
  intros b n Hb.
  assert (P : wgt b n <= 1).
  { pose proof (bpw_pos b n Hb) as Hp.
    pn7_hyp_Qlt Hp Pbp.
    assert (H1 : 1 <= 1 * bpw b n).
    { rewrite Qmult_1_l.
      pose proof (bpw_ge1 b n Hb) as Hge.
      pn7_hyp_Qle Hge Pg. exact Pg. }
    pose proof (Qle_shift_inv_r (bpw b n) 1%Q Pbp H1) as Hs.
    assert (E : 1 / bpw b n == Qinv (bpw b n)) by (unfold Qdiv; apply Qmult_1_l).
    rewrite <- E in Hs.
    unfold wgt. exact Hs. }
  pn7_goal_Qle P.
Defined.

Lemma wgt_0 : forall b : N, QeqS (wgt b 0%N) 1.
Proof.
  intro b.
  assert (P : wgt b 0%N == 1).
  { unfold wgt.
    assert (Hb0 : bpw b 0%N == 1) by (unfold bpw; reflexivity).
    rewrite Hb0. reflexivity. }
  pn7_goal_Qeq P.
Defined.

Lemma wgt_succ :
  forall (b n : N), NleS 2%N b -> QeqS (wgt b (N.succ n)) (wgt b n / injN b).
Proof.
  intros b n Hb.
  assert (P : wgt b (N.succ n) == wgt b n / injN b).
  { pose proof (bpw_succ b n) as Hbs.
    assert (Hbsp : bpw b (N.succ n) == bpw b n * injN b)
      by (apply Qeq_bool_iff; destruct Hbs; reflexivity).
    assert (Hb1 : (1 <= b)%N) by (pn7_hyp_Nle Hb Pb; lia).
    assert (Hb1s : NleS 1%N b) by (apply pn7_leb_intro; exact Hb1).
    pose proof (injN_ge1_nz b Hb1s) as Hnz2.
    pose proof (bpw_nz b n Hb) as Hnz1.
    pose proof (qinv_split (bpw b n) (injN b) Hnz1 Hnz2) as Hq.
    assert (Hqp : 1 / (bpw b n * injN b) == (1 / bpw b n) * (1 / injN b))
      by (apply Qeq_bool_iff; destruct Hq; reflexivity).
    unfold wgt. rewrite Hbsp, Hqp.
    rewrite (div_mul_one (1 / bpw b n) (injN b)).
    reflexivity. }
  pn7_goal_Qeq P.
Defined.

Lemma wgt_add :
  forall (b n m : N), NleS 2%N b -> QeqS (wgt b (n + m)%N) (wgt b n * wgt b m).
Proof.
  intros b n m Hb.
  assert (P : wgt b (n + m)%N == wgt b n * wgt b m).
  { pose proof (bpw_add b n m) as Hba.
    assert (Hbap : bpw b (n + m)%N == bpw b n * bpw b m)
      by (apply Qeq_bool_iff; destruct Hba; reflexivity).
    pose proof (bpw_nz b n Hb) as Hnz1.
    pose proof (bpw_nz b m Hb) as Hnz2.
    pose proof (qinv_split (bpw b n) (bpw b m) Hnz1 Hnz2) as Hq.
    assert (Hqp : 1 / (bpw b n * bpw b m) == (1 / bpw b n) * (1 / bpw b m))
      by (apply Qeq_bool_iff; destruct Hq; reflexivity).
    unfold wgt. rewrite Hbap, Hqp. reflexivity. }
  pn7_goal_Qeq P.
Defined.

Lemma wgt_anti :
  forall (b M s : N), NleS 2%N b -> NleS M s -> QleS (wgt b s) (wgt b M).
Proof.
  intros b M s Hb HM.
  pose proof (bpw_pos b M Hb) as Hp.
  exact (qinv_anti (bpw b M) (bpw b s) Hp (bpw_mono b M s Hb HM)).
Defined.

(* ------------------------------------------------------------------------- *)
(* 5. Digit Truncation Values                                                *)
(* ------------------------------------------------------------------------- *)

Definition truncVal (b : N) (d : N -> N) (K : N) : Q :=
  N.peano_rect (fun _ => Q) 0%Q
    (fun k prev => prev + injN (d (N.succ k)) / bpw b (N.succ k)) K.

Lemma truncVal_0_eq : forall (b : N) (d : N -> N), truncVal b d 0%N = 0%Q.
Proof.
  intros b d. unfold truncVal. rewrite N.peano_rect_base. reflexivity.
Defined.

Lemma truncVal_succ_eq :
  forall (b : N) (d : N -> N) (K : N),
    truncVal b d (N.succ K)
    = truncVal b d K + injN (d (N.succ K)) / bpw b (N.succ K).
Proof.
  intros b d K. unfold truncVal. rewrite N.peano_rect_succ. cbn beta. reflexivity.
Defined.

Lemma truncVal_ext_eq :
  forall (b : N) (d1 d2 : N -> N) (K : N),
    (forall n : N, NleS n K -> NeqS (d1 n) (d2 n)) ->
    QeqS (truncVal b d1 K) (truncVal b d2 K).
Proof.
  intros b d1 d2 K.
  induction K as [| k IH] using N.peano_rect; intros Hag.
  - rewrite (truncVal_0_eq b d1), (truncVal_0_eq b d2).
    exact (booleq_refl true).
  - assert (Hks : NleS k (N.succ k)) by (apply pn7_leb_intro; lia).
    assert (Hdk : d1 (N.succ k) = d2 (N.succ k)).
    { apply N.eqb_eq. destruct (Hag (N.succ k) (NleS_refl (N.succ k))). reflexivity. }
    assert (IHp : truncVal b d1 k == truncVal b d2 k).
    { apply Qeq_bool_iff.
      destruct (IH (fun n Hn => Hag n (NleS_trans n k (N.succ k) Hn Hks))).
      reflexivity. }
    assert (P : truncVal b d1 (N.succ k) == truncVal b d2 (N.succ k)).
    { rewrite (truncVal_succ_eq b d1 k), (truncVal_succ_eq b d2 k), Hdk, IHp.
      reflexivity. }
    pn7_goal_Qeq P.
Defined.

(* ------------------------------------------------------------------------- *)
(* 6. Geometric Tail Sums                                                    *)
(* ------------------------------------------------------------------------- *)

Definition geomSum (b s K : N) : Q :=
  N.peano_rect (fun _ => Q) 0%Q
    (fun k prev => 1 / bpw b (N.succ (s + k)) + prev) K.

Lemma geomSum_0_eq : forall (b s : N), geomSum b s 0%N = 0%Q.
Proof.
  intros b s. unfold geomSum. rewrite N.peano_rect_base. reflexivity.
Defined.

Lemma geomSum_succ_eq :
  forall (b s K : N),
    geomSum b s (N.succ K) = 1 / bpw b (N.succ (s + K)) + geomSum b s K.
Proof.
  intros b s K. unfold geomSum. rewrite N.peano_rect_succ. cbn beta. reflexivity.
Defined.

Lemma geomSum_scaled_eq :
  forall (b K : N), NleS 2%N b ->
    QeqS (geomSum b 0%N K * injN (b - 1)%N) (1 - wgt b K).
Proof.
  intros b K Hb.
  induction K as [| k IH] using N.peano_rect.
  - rewrite (geomSum_0_eq b 0%N).
    assert (P : 0%Q * injN (b - 1)%N == 1 - wgt b 0%N).
    { pose proof (wgt_0 b) as Hw0.
      assert (Hw0p : wgt b 0%N == 1) by (apply Qeq_bool_iff; destruct Hw0; reflexivity).
      rewrite Hw0p. ring. }
    pn7_goal_Qeq P.
  - assert (Hb1 : (1 <= b)%N) by (pn7_hyp_Nle Hb Pb; lia).
    assert (Hb1s : NleS 1%N b) by (apply pn7_leb_intro; exact Hb1).
    pose proof (injN_sub_eq b Hb1s) as Hsub.
    assert (Hsubp : injN (b - 1)%N == injN b - 1)
      by (apply Qeq_bool_iff; destruct Hsub; reflexivity).
    pose proof (wgt_succ b k Hb) as Hws.
    assert (Hwsp : wgt b (N.succ k) == wgt b k / injN b)
      by (apply Qeq_bool_iff; destruct Hws; reflexivity).
    assert (Hbv : injN b * wgt b (N.succ k) == wgt b k).
    { rewrite Hwsp.
      apply Qmult_div_r. exact (injN_ge1_nz b Hb1s). }
    assert (Hvm : wgt b (N.succ k) * injN (b - 1)%N == wgt b k - wgt b (N.succ k)).
    { rewrite (Qmult_comm (wgt b (N.succ k)) (injN (b - 1)%N)).
      rewrite Hsubp.
      unfold Qminus.
      rewrite Qmult_plus_distr_l, Hbv.
      ring. }
    assert (IHp : geomSum b 0%N k * injN (b - 1)%N == 1 - wgt b k)
      by (apply Qeq_bool_iff; destruct IH; reflexivity).
    assert (IH2 : geomSum b 0%N k * (injN b - 1) == 1 - wgt b k).
    { rewrite <- Hsubp. exact IHp. }
    assert (P : geomSum b 0%N (N.succ k) * injN (b - 1)%N == 1 - wgt b (N.succ k)).
    { rewrite (geomSum_succ_eq b 0%N k), N.add_0_l.
      change (1 / bpw b (N.succ k)) with (wgt b (N.succ k)).
      rewrite Qmult_plus_distr_l, Hvm, Hsubp, IH2.
      ring. }
    pn7_goal_Qeq P.
Defined.

Lemma geomSum_scale :
  forall (b s K : N), NleS 2%N b ->
    QeqS (geomSum b s K) (wgt b s * geomSum b 0%N K).
Proof.
  intros b s K Hb.
  induction K as [| k IH] using N.peano_rect.
  - rewrite (geomSum_0_eq b s), (geomSum_0_eq b 0%N).
    assert (P : 0%Q == wgt b s * 0%Q) by ring.
    pn7_goal_Qeq P.
  - assert (IHp : geomSum b s k == wgt b s * geomSum b 0%N k)
      by (apply Qeq_bool_iff; destruct IH; reflexivity).
    assert (Ha1 : 1 / bpw b (N.succ (s + k)) == wgt b s * wgt b (N.succ k)).
    { assert (H1 : wgt b (N.succ (s + k)) == wgt b (s + N.succ k))
        by (rewrite N.add_succ_r; reflexivity).
      pose proof (wgt_add b s (N.succ k) Hb) as Hwa.
      assert (Hwap : wgt b (s + N.succ k) == wgt b s * wgt b (N.succ k))
        by (apply Qeq_bool_iff; destruct Hwa; reflexivity).
      rewrite H1, Hwap. reflexivity. }
    assert (P : geomSum b s (N.succ k) == wgt b s * geomSum b 0%N (N.succ k)).
    { rewrite (geomSum_succ_eq b s k), (geomSum_succ_eq b 0%N k).
      rewrite IHp, N.add_0_l, Ha1.
      change (1 / bpw b (N.succ k)) with (wgt b (N.succ k)).
      ring. }
    pn7_goal_Qeq P.
Defined.

Lemma tdiff_chain_wgt :
  forall (b s J : N), NleS 2%N b ->
    QleS (injN (b - 1)%N * geomSum b s J)
         (wgt b s * (injN b / injN (b - 1)%N)).
Proof.
  intros b s J Hb.
  pose proof (geomSum_scale b s J Hb) as Hsc.
  assert (Hscp : geomSum b s J == wgt b s * geomSum b 0%N J)
    by (apply Qeq_bool_iff; destruct Hsc; reflexivity).
  pose proof (geomSum_scaled_eq b J Hb) as Hg0.
  assert (Hg0p : geomSum b 0%N J * injN (b - 1)%N == 1 - wgt b J)
    by (apply Qeq_bool_iff; destruct Hg0; reflexivity).
  pose proof (wgt_pos b s Hb) as Hwp.
  pn7_hyp_Qlt Hwp Pws0.
  assert (Pw : 0 <= wgt b s) by exact (Qlt_le_weak _ _ Pws0).
  pose proof (wgt_pos b J Hb) as HwJ.
  pn7_hyp_Qlt HwJ PwJ0.
  assert (PwJ : 0 <= wgt b J) by exact (Qlt_le_weak _ _ PwJ0).
  pose proof (ratio_ge1 b Hb) as Hrg.
  pn7_hyp_Qle Hrg Pr.
  assert (Pz1 : 1 - wgt b J <= 1).
  { apply Qle_minus_iff.
    assert (Hn : 1 + - (1 - wgt b J) == wgt b J) by ring.
    rewrite Hn.
    exact PwJ. }
  assert (Pc : wgt b s * (1 - wgt b J) <= wgt b s).
  { pose proof (Qmult_le_compat_r (1 - wgt b J) 1 (wgt b s) Pz1 Pw) as Hm.
    rewrite Qmult_1_l, (Qmult_comm (1 - wgt b J) (wgt b s)) in Hm.
    exact Hm. }
  assert (Pd : wgt b s <= wgt b s * (injN b / injN (b - 1)%N)).
  { pose proof (Qmult_le_compat_r 1 (injN b / injN (b - 1)%N) (wgt b s) Pr Pw) as Hm.
    rewrite Qmult_1_l, (Qmult_comm (injN b / injN (b - 1)%N) (wgt b s)) in Hm.
    exact Hm. }
  assert (P : injN (b - 1)%N * geomSum b s J <= wgt b s * (injN b / injN (b - 1)%N)).
  { rewrite Hscp.
    assert (E2 : injN (b - 1)%N * (wgt b s * geomSum b 0%N J)
                 == wgt b s * (geomSum b 0%N J * injN (b - 1)%N)) by ring.
    rewrite E2, Hg0p.
    apply (Qle_trans _ _ _ Pc Pd). }
  pn7_goal_Qle P.
Defined.

(* ------------------------------------------------------------------------- *)
(* 7. Master Tail Difference Bound                                           *)
(* ------------------------------------------------------------------------- *)

Lemma tdiff_tail_bound :
  forall (b : N) (d1 d2 : N -> N) (s J : N),
    NleS 2%N b ->
    (forall n : N, NltS (d1 n) b) ->
    (forall n : N, NltS (d2 n) b) ->
    (forall n : N, NleS n s -> NeqS (d1 n) (d2 n)) ->
    (forall n : N, NltS s n ->
       QleS (Qabs (injN (d1 n) - injN (d2 n))) (injN (b - 1)%N)) ->
    QleS (Qabs (truncVal b d1 (s + J) - truncVal b d2 (s + J)))
         (injN (b - 1)%N * geomSum b s J).
Proof.
  intros b d1 d2 s J Hb H1 H2 Hag Hpos.
  induction J as [| j IH] using N.peano_rect.
  - rewrite N.add_0_r.
    assert (Heq : truncVal b d1 s == truncVal b d2 s).
    { apply Qeq_bool_iff. destruct (truncVal_ext_eq b d1 d2 s Hag). reflexivity. }
    assert (Hz : truncVal b d1 s - truncVal b d2 s == 0) by (rewrite Heq; ring).
    assert (P : Qabs (truncVal b d1 s - truncVal b d2 s)
                <= injN (b - 1)%N * geomSum b s 0%N).
    { rewrite Hz, (Qabs_pos 0 (Qle_refl 0)), (geomSum_0_eq b s), Qmult_0_r.
      apply Qle_refl. }
    pn7_goal_Qle P.
  - rewrite N.add_succ_r.
    assert (Hqgt : (s < N.succ (s + j))%N) by lia.
    assert (Hposq : NltS s (N.succ (s + j))) by (apply pn7_ltb_intro; exact Hqgt).
    pose proof (truncVal_succ_eq b d1 (s + j)) as Hr1.
    pose proof (truncVal_succ_eq b d2 (s + j)) as Hr2.
    pose proof (geomSum_succ_eq b s j) as Hrg.
    pose proof (IH) as IHs.
    pn7_hyp_Qle IHs PIH.
    assert (P3 : Qabs (injN (d1 (N.succ (s + j))) / bpw b (N.succ (s + j))
                       - injN (d2 (N.succ (s + j))) / bpw b (N.succ (s + j)))
                 <= injN (b - 1)%N * (1 / bpw b (N.succ (s + j)))).
    { pose proof (div_sub (injN (d1 (N.succ (s + j))))
                    (injN (d2 (N.succ (s + j)))) (bpw b (N.succ (s + j)))) as Hds.
      assert (Hdsp : injN (d1 (N.succ (s + j))) / bpw b (N.succ (s + j))
                     - injN (d2 (N.succ (s + j))) / bpw b (N.succ (s + j))
                     == (injN (d1 (N.succ (s + j))) - injN (d2 (N.succ (s + j))))
                        / bpw b (N.succ (s + j)))
        by (apply Qeq_bool_iff; destruct Hds; reflexivity).
      pose proof (abs_div (injN (d1 (N.succ (s + j))) - injN (d2 (N.succ (s + j))))
                    (bpw b (N.succ (s + j))) (bpw_pos b (N.succ (s + j)) Hb)) as Had.
      assert (Hadp : Qabs ((injN (d1 (N.succ (s + j))) - injN (d2 (N.succ (s + j))))
                           / bpw b (N.succ (s + j)))
                     == Qabs (injN (d1 (N.succ (s + j))) - injN (d2 (N.succ (s + j))))
                        / bpw b (N.succ (s + j)))
        by (apply Qeq_bool_iff; destruct Had; reflexivity).
      pose proof (Hpos (N.succ (s + j)) Hposq) as Hpd.
      pn7_hyp_Qle Hpd Ppd.
      pose proof (wgt_pos b (N.succ (s + j)) Hb) as Hwp.
      pn7_hyp_Qlt Hwp Pwp0.
      assert (Pwn : 0 <= 1 / bpw b (N.succ (s + j)))
        by exact (Qlt_le_weak _ _ Pwp0).
      assert (Pd1 : Qabs (injN (d1 (N.succ (s + j))) - injN (d2 (N.succ (s + j))))
                    <= injN (b - 1)%N) by exact Ppd.
      pose proof (div_mul_one (Qabs (injN (d1 (N.succ (s + j))) - injN (d2 (N.succ (s + j)))))
                    (bpw b (N.succ (s + j)))) as Hdm.
      assert (Hdmp : Qabs (injN (d1 (N.succ (s + j))) - injN (d2 (N.succ (s + j))))
                     / bpw b (N.succ (s + j))
                     == Qabs (injN (d1 (N.succ (s + j))) - injN (d2 (N.succ (s + j))))
                        * (1 / bpw b (N.succ (s + j))))
        by exact Hdm.
      rewrite Hdsp, Hadp, Hdmp.
      apply Qmult_le_compat_r.
      - exact Pd1.
      - exact Pwn. }
    assert (Pf : Qabs (truncVal b d1 (N.succ (s + j)) - truncVal b d2 (N.succ (s + j)))
                 <= injN (b - 1)%N
                    * geomSum b s (N.succ j)).
    { assert (E1 : (truncVal b d1 (s + j)
                    + injN (d1 (N.succ (s + j))) / bpw b (N.succ (s + j)))
                   - (truncVal b d2 (s + j)
                      + injN (d2 (N.succ (s + j))) / bpw b (N.succ (s + j)))
                   == (truncVal b d1 (s + j) - truncVal b d2 (s + j))
                      + (injN (d1 (N.succ (s + j))) / bpw b (N.succ (s + j))
                         - injN (d2 (N.succ (s + j))) / bpw b (N.succ (s + j))))
        by ring.
      rewrite Hr1, Hr2, E1, Hrg.
      pose proof (Qabs_triangle (truncVal b d1 (s + j) - truncVal b d2 (s + j))
                  (injN (d1 (N.succ (s + j))) / bpw b (N.succ (s + j))
                   - injN (d2 (N.succ (s + j))) / bpw b (N.succ (s + j)))) as Htri.
      assert (Psum : Qabs (truncVal b d1 (s + j) - truncVal b d2 (s + j))
                     + Qabs (injN (d1 (N.succ (s + j))) / bpw b (N.succ (s + j))
                             - injN (d2 (N.succ (s + j))) / bpw b (N.succ (s + j)))
                     <= injN (b - 1)%N * geomSum b s j
                        + injN (b - 1)%N * (1 / bpw b (N.succ (s + j)))).
      { apply Qplus_le_compat.
        - exact PIH.
        - exact P3. }
      assert (Eord : injN (b - 1)%N * geomSum b s j
                     + injN (b - 1)%N * (1 / bpw b (N.succ (s + j)))
                     == injN (b - 1)%N
                        * (1 / bpw b (N.succ (s + j)) + geomSum b s j)) by ring.
      rewrite Eord in Psum.
      exact (Qle_trans _ _ _ Htri Psum). }
    pn7_goal_Qle Pf.
Defined.

(* ------------------------------------------------------------------------- *)
(* 8. Block Insertion (Read-Function Form)                                   *)
(* ------------------------------------------------------------------------- *)

Definition insertAt (d w : N -> N) (s m : N) : N -> N :=
  fun n => if N.leb n s then d n
           else if N.leb n (s + m)%N then w (n - s)%N
           else d (n - m)%N.

Lemma insertAt_prefix :
  forall (d w : N -> N) (s m n : N), NleS n s -> insertAt d w s m n = d n.
Proof.
  intros d w s m n H.
  unfold insertAt.
  assert (Eb : N.leb n s = true) by (apply N.leb_le; pn7_hyp_Nle H P; exact P).
  rewrite Eb. reflexivity.
Defined.

Lemma insertAt_mid :
  forall (d w : N -> N) (s m n : N),
    NltS s n -> NleS n (s + m)%N -> insertAt d w s m n = w (n - s)%N.
Proof.
  intros d w s m n H Hm.
  pn7_hyp_Nlt H Pn.
  pn7_hyp_Nle Hm Pm.
  unfold insertAt.
  assert (Eb1 : N.leb n s = false).
  { destruct (N.leb n s) eqn:E.
    - exfalso. apply N.leb_le in E. lia.
    - reflexivity. }
  rewrite Eb1.
  assert (Eb2 : N.leb n (s + m)%N = true) by (apply N.leb_le; exact Pm).
  rewrite Eb2. reflexivity.
Defined.

Lemma insertAt_tail :
  forall (d w : N -> N) (s m n : N),
    NltS (s + m)%N n -> insertAt d w s m n = d (n - m)%N.
Proof.
  intros d w s m n H.
  pn7_hyp_Nlt H Pn.
  unfold insertAt.
  assert (Eb1 : N.leb n s = false).
  { destruct (N.leb n s) eqn:E.
    - exfalso. apply N.leb_le in E. lia.
    - reflexivity. }
  rewrite Eb1.
  assert (Eb2 : N.leb n (s + m)%N = false).
  { destruct (N.leb n (s + m)%N) eqn:E.
    - exfalso. apply N.leb_le in E. lia.
    - reflexivity. }
  rewrite Eb2. reflexivity.
Defined.

Lemma insertAt_range :
  forall (b : N) (d w : N -> N) (s m n : N),
    NleS 2%N b ->
    (forall j : N, NltS (w j) b) ->
    (forall j : N, NltS (d j) b) ->
    NltS s n -> NltS (insertAt d w s m n) b.
Proof.
  intros b d w s m n Hb Hw Hd H.
  unfold insertAt.
  destruct (N.leb n s) eqn:E1.
  - exact (Hd n).
  - destruct (N.leb n (s + m)%N) eqn:E2.
    + exact (Hw (n - s)%N).
    + exact (Hd (n - m)%N).
Defined.

Lemma insertAt_agree_prefix :
  forall (d w : N -> N) (s m : N) (n : N),
    NleS n s -> NeqS (insertAt d w s m n) (d n).
Proof.
  intros d w s m n H.
  rewrite insertAt_prefix by (exact H).
  apply NeqS_refl.
Defined.

(* ------------------------------------------------------------------------- *)
(* 9. Main Theorems: Prefix Agreement, Insertion, Run Blocks, Epsilon Form   *)
(* ------------------------------------------------------------------------- *)

Lemma ratio_mul_cancel :
  forall b : N, NleS 2%N b -> injN (b - 1)%N * (injN b / injN (b - 1)%N) == injN b.
Proof.
  intros b Hb.
  assert (Hb1 : (1 <= b - 1)%N) by (pn7_hyp_Nle Hb Pb; lia).
  assert (Hm1s : NleS 1%N (b - 1)%N) by (apply pn7_leb_intro; exact Hb1).
  pose proof (injN_ge1_pos (b - 1)%N Hm1s) as Pmp.
  pn7_hyp_Qlt Pmp Pmpp.
  assert (Hm0 : ~ injN (b - 1)%N == 0).
  { intro Hc.
    rewrite Hc in Pmpp.
    exfalso.
    apply (Qlt_not_le 0 0 Pmpp).
    apply Qle_refl. }
  apply Qmult_div_r. exact Hm0.
Defined.

Theorem agree_prefix_bound :
  forall (b : N) (d d' : N -> N) (s : N),
    NleS 2%N b ->
    (forall n : N, NltS (d n) b) ->
    (forall n : N, NltS (d' n) b) ->
    (forall n : N, NleS n s -> NeqS (d n) (d' n)) ->
    forall K : N,
      QleS (Qabs (truncVal b d K - truncVal b d' K))
           (wgt b s * (injN b / injN (b - 1)%N)).
Proof.
  intros b d d' s Hb Hd Hd' Hag K.
  destruct (N.leb K s) eqn:EK.
  - assert (Hks : NleS K s) by (apply pn7_leb_intro; exact (proj1 (N.leb_le K s) EK)).
    assert (Heq : truncVal b d K == truncVal b d' K).
    { apply Qeq_bool_iff.
      destruct (truncVal_ext_eq b d d' K
                  (fun n Hn => Hag n (NleS_trans n K s Hn Hks))).
      reflexivity. }
    assert (Hz : truncVal b d K - truncVal b d' K == 0) by (rewrite Heq; ring).
    assert (P : Qabs (truncVal b d K - truncVal b d' K)
                <= wgt b s * (injN b / injN (b - 1)%N)).
    { rewrite Hz, (Qabs_pos 0 (Qle_refl 0)).
      pose proof (qleS_zero_mul (wgt b s) (injN b / injN (b - 1)%N)
                    (QltS_leS _ _ (wgt_pos b s Hb))
                    (QltS_leS _ _ (ratio_pos b Hb))) as Pz.
      pn7_hyp_Qle Pz Pzp.
      exact Pzp. }
    pn7_goal_Qle P.
  - assert (Hc : ~ (K <= s)%N).
    { intro Hc2. apply N.leb_le in Hc2. rewrite Hc2 in EK. discriminate EK. }
    assert (HsK : (s <= K)%N) by lia.
    assert (HJ : (s + (K - s)%N)%N = K).
    { pose proof (N.sub_add s K HsK) as H1.
      rewrite N.add_comm in H1. exact H1. }
    rewrite <- HJ.
    pose proof (tdiff_tail_bound b d d' s (K - s)%N Hb Hd Hd' Hag
                  (fun n Hn => digit_diff_abs b (d n) (d' n) (Hd n) (Hd' n))) as HM.
    pn7_hyp_Qle HM HP.
    pose proof (tdiff_chain_wgt b s (K - s)%N Hb) as HC.
    pn7_hyp_Qle HC PC.
    assert (P : Qabs (truncVal b d (s + (K - s)%N) - truncVal b d' (s + (K - s)%N))
                <= wgt b s * (injN b / injN (b - 1)%N)).
    { exact (Qle_trans _ _ _ HP PC). }
    pn7_goal_Qle P.
Defined.

Theorem insertion_value_bound :
  forall (b : N) (d w : N -> N) (s m : N),
    NleS 2%N b ->
    (forall n : N, NltS (d n) b) ->
    (forall j : N, NltS (w j) b) ->
    forall K : N,
      QleS (Qabs (truncVal b (insertAt d w s m) K - truncVal b d K))
           ((2 # 1) * wgt b s * (injN b / injN (b - 1)%N)).
Proof.
  intros b d w s m Hb Hd Hw K.
  destruct (N.leb K s) eqn:EK.
  - assert (Hks : NleS K s) by (apply pn7_leb_intro; exact (proj1 (N.leb_le K s) EK)).
    assert (Heq : truncVal b (insertAt d w s m) K == truncVal b d K).
    { apply Qeq_bool_iff.
      destruct (truncVal_ext_eq b (insertAt d w s m) d K
                  (fun n Hn => insertAt_agree_prefix d w s m n
                                  (NleS_trans n K s Hn Hks))).
      reflexivity. }
    assert (Hz : truncVal b (insertAt d w s m) K - truncVal b d K == 0)
      by (rewrite Heq; ring).
    assert (P : Qabs (truncVal b (insertAt d w s m) K - truncVal b d K)
                <= (2 # 1) * wgt b s * (injN b / injN (b - 1)%N)).
    { rewrite Hz, (Qabs_pos 0 (Qle_refl 0)).
      assert (Pw2 : QleS 0 ((2 # 1) * wgt b s)).
      { apply qleS_zero_mul.
        - exact q_two_nonneg.
        - apply QltS_leS. apply (wgt_pos b s Hb). }
      pose proof (qleS_zero_mul ((2 # 1) * wgt b s) (injN b / injN (b - 1)%N) Pw2
                    (QltS_leS _ _ (ratio_pos b Hb))) as Pz.
      pn7_hyp_Qle Pz Pzp.
      exact Pzp. }
    pn7_goal_Qle P.
  - assert (Hc : ~ (K <= s)%N).
    { intro Hc2. apply N.leb_le in Hc2. rewrite Hc2 in EK. discriminate EK. }
    assert (HsK : (s <= K)%N) by lia.
    assert (HJ : (s + (K - s)%N)%N = K).
    { pose proof (N.sub_add s K HsK) as H1.
      rewrite N.add_comm in H1. exact H1. }
    rewrite <- HJ.
    assert (Hrange : forall n : N, NltS (insertAt d w s m n) b).
    { intro n. destruct (N.leb n s) eqn:En.
      - rewrite insertAt_prefix by (apply pn7_leb_intro; exact (proj1 (N.leb_le n s) En)).
        exact (Hd n).
      - apply (insertAt_range b d w s m n Hb Hw Hd).
        assert (Hlt : (s < n)%N).
        { assert (Hc2 : ~ (n <= s)%N).
          { intro Hx. apply N.leb_le in Hx. rewrite Hx in En. discriminate En. }
          lia. }
        pn7_goal_Nlt Hlt. }
    pose proof (tdiff_tail_bound b (insertAt d w s m) d s (K - s)%N Hb Hrange Hd
                  (fun n Hn => insertAt_agree_prefix d w s m n Hn)
                  (fun n Hn => digit_diff_abs b (insertAt d w s m n) (d n)
                                (Hrange n) (Hd n))) as HM.
    pn7_hyp_Qle HM HP.
    pose proof (tdiff_chain_wgt b s (K - s)%N Hb) as HC.
    pn7_hyp_Qle HC PC.
    pose proof (wgt_pos b s Hb) as Hwp.
    pn7_hyp_Qlt Hwp Pws0.
    assert (Pw : 0 <= wgt b s) by exact (Qlt_le_weak _ _ Pws0).
    pose proof (ratio_pos b Hb) as Hrp.
    pn7_hyp_Qlt Hrp Prp0.
    assert (Pr : 0 <= injN b / injN (b - 1)%N) by exact (Qlt_le_weak _ _ Prp0).
    assert (E1 : ((2 # 1) * wgt b s) * (injN b / injN (b - 1)%N)
                 == (2 # 1) * (wgt b s * (injN b / injN (b - 1)%N))) by ring.
    assert (P2 : wgt b s * (injN b / injN (b - 1)%N)
                 <= (2 # 1) * wgt b s * (injN b / injN (b - 1)%N)).
    { rewrite <- (Qmult_1_l (wgt b s * (injN b / injN (b - 1)%N))).
      rewrite E1.
      pose proof (qleS_zero_mul (wgt b s) (injN b / injN (b - 1)%N)
                    (QltS_leS _ _ Hwp) (QltS_leS _ _ Hrp)) as Pwr.
      pn7_hyp_Qle Pwr Pwrp.
      assert (P12 : 1 <= (2 # 1)) by (unfold Qle; simpl; lia).
      pose proof (Qmult_le_compat_r 1 (2 # 1)
                    (wgt b s * (injN b / injN (b - 1)%N)) P12 Pwrp) as Hm.
      exact Hm. }
    assert (P : Qabs (truncVal b (insertAt d w s m) (s + (K - s)%N)
                      - truncVal b d (s + (K - s)%N))
                <= (2 # 1) * wgt b s * (injN b / injN (b - 1)%N)).
    { exact (Qle_trans _ _ _ (Qle_trans _ _ _ HP PC) P2). }
    pn7_goal_Qle P.
Defined.

Theorem run_block_specialization :
  forall (b : N) (d : N -> N) (s m a : N),
    NleS 2%N b ->
    (forall n : N, NltS (d n) b) ->
    NltS a b ->
    forall K : N,
      QleS (Qabs (truncVal b (insertAt d (fun _ => a) s m) K - truncVal b d K))
           ((2 # 1) * wgt b s * (injN b / injN (b - 1)%N)).
Proof.
  intros b d s m a Hb Hd Ha K.
  exact (insertion_value_bound b d (fun _ : N => a) s m Hb Hd (fun j => Ha) K).
Defined.

Theorem run_block_contribution :
  forall (b s m a : N),
    NleS 2%N b -> NltS a b ->
    QleS (injN a * geomSum b s m)
         (injN a * wgt b s * (injN b / injN (b - 1)%N)).
Proof.
  intros b s m a Hb Ha.
  pose proof (geomSum_scale b s m Hb) as Hsc.
  assert (Hscp : geomSum b s m == wgt b s * geomSum b 0%N m)
    by (apply Qeq_bool_iff; destruct Hsc; reflexivity).
  pose proof (geomSum_scaled_eq b m Hb) as Hg0.
  assert (Hg0p : geomSum b 0%N m * injN (b - 1)%N == 1 - wgt b m)
    by (apply Qeq_bool_iff; destruct Hg0; reflexivity).
  pose proof (wgt_pos b m Hb) as Hwp.
  pn7_hyp_Qlt Hwp Pw0.
  assert (Pwm : 0 <= wgt b m) by exact (Qlt_le_weak _ _ Pw0).
  pn7_hyp_Nle Hb Pb.
  assert (Hb1 : (1 <= b - 1)%N) by lia.
  assert (Hbn1 : (1 <= b)%N) by lia.
  assert (Hm1s : NleS 1%N (b - 1)%N) by (apply pn7_leb_intro; exact Hb1).
  assert (Hb1s : NleS 1%N b) by (apply pn7_leb_intro; exact Hbn1).
  assert (Pgb1 : 1 <= injN b).
  { pose proof (injN_ge1_le b Hb1s) as Hp.
    pn7_hyp_Qle Hp Hpp. exact Hpp. }
  assert (Pl : geomSum b 0%N m * injN (b - 1)%N
               <= (injN b / injN (b - 1)%N) * injN (b - 1)%N).
  { pose proof (ratio_mul_cancel b Hb) as Hqr.
    assert (E1 : (injN b / injN (b - 1)%N) * injN (b - 1)%N == injN b).
    { rewrite (Qmult_comm (injN b / injN (b - 1)%N) (injN (b - 1)%N)).
      exact Hqr. }
    rewrite E1, Hg0p.
    assert (Hle1 : 1 - wgt b m <= 1).
    { apply Qle_minus_iff.
      assert (Hn : 1 + - (1 - wgt b m) == wgt b m) by ring.
      rewrite Hn.
      exact Pwm. }
    exact (Qle_trans (1 - wgt b m) 1 (injN b) Hle1 Pgb1). }
  assert (PLs : QleS (geomSum b 0%N m * injN (b - 1)%N)
                     ((injN b / injN (b - 1)%N) * injN (b - 1)%N))
    by pn7_goal_Qle Pl.
  pose proof (qleS_cancel_r (geomSum b 0%N m) (injN b / injN (b - 1)%N)
                (injN (b - 1)%N) PLs (injN_ge1_pos (b - 1)%N Hm1s)) as PGset.
  pn7_hyp_Qle PGset PGp.
  pose proof (injN_nonneg a) as Pna.
  pn7_hyp_Qle Pna Pnap.
  assert (Paw : QleS 0 (injN a * wgt b s)).
  { apply qleS_zero_mul.
    - exact Pna.
    - apply QltS_leS. apply (wgt_pos b s Hb). }
  pn7_hyp_Qle Paw Pawp.
  assert (P : injN a * geomSum b s m
              <= injN a * wgt b s * (injN b / injN (b - 1)%N)).
  { rewrite Hscp.
    assert (E2 : injN a * (wgt b s * geomSum b 0%N m)
                 == (injN a * wgt b s) * geomSum b 0%N m) by ring.
    rewrite E2.
    rewrite (Qmult_comm (injN a * wgt b s) (geomSum b 0%N m)).
    rewrite (Qmult_comm (injN a * wgt b s) (injN b / injN (b - 1)%N)).
    pose proof (Qmult_le_compat_r (geomSum b 0%N m) (injN b / injN (b - 1)%N)
                  (injN a * wgt b s) PGp Pawp) as Hm.
    exact Hm. }
  pn7_goal_Qle P.
Defined.

Theorem macro_stability_epsilon :
  forall (b M s m : N) (eps : Q) (d w : N -> N),
    NleS 2%N b ->
    (forall n : N, NltS (d n) b) ->
    (forall j : N, NltS (w j) b) ->
    QltS 0 eps ->
    NleS M s ->
    QltS ((2 # 1) * wgt b M * (injN b / injN (b - 1)%N)) eps ->
    forall K : N,
      QltS (Qabs (truncVal b (insertAt d w s m) K - truncVal b d K)) eps.
Proof.
  intros b M s m eps d w Hb Hd Hw Heps HMs HltM K.
  pose proof (insertion_value_bound b d w s m Hb Hd Hw K) as Hiv.
  pn7_hyp_Qle Hiv Piv.
  pose proof (wgt_anti b M s Hb HMs) as Hwa.
  pn7_hyp_Qle Hwa Hwap.
  pose proof (ratio_pos b Hb) as Hrp.
  pn7_hyp_Qlt Hrp Prp0.
  assert (Pr : 0 <= injN b / injN (b - 1)%N) by exact (Qlt_le_weak _ _ Prp0).
  assert (P2n : QleS 0 (2 # 1)) by exact q_two_nonneg.
  assert (Pinner : wgt b s * (injN b / injN (b - 1)%N)
                   <= wgt b M * (injN b / injN (b - 1)%N)).
  { apply Qmult_le_compat_r.
    - exact Hwap.
    - exact Pr. }
  assert (Pstep : (2 # 1) * wgt b s * (injN b / injN (b - 1)%N)
                  <= (2 # 1) * wgt b M * (injN b / injN (b - 1)%N)).
  { assert (Ea : (2 # 1) * wgt b s * (injN b / injN (b - 1)%N)
                 == (wgt b s * (injN b / injN (b - 1)%N)) * (2 # 1)) by ring.
    assert (Eb : (2 # 1) * wgt b M * (injN b / injN (b - 1)%N)
                 == (wgt b M * (injN b / injN (b - 1)%N)) * (2 # 1)) by ring.
    rewrite Ea, Eb.
    pn7_hyp_Qle P2n P2np.
    pose proof (Qmult_le_compat_r (wgt b s * (injN b / injN (b - 1)%N))
                  (wgt b M * (injN b / injN (b - 1)%N)) (2 # 1) Pinner P2np) as Hm.
    exact Hm. }
  pn7_hyp_Qlt HltM PltM.
  assert (P : Qabs (truncVal b (insertAt d w s m) K - truncVal b d K) < eps).
  { exact (Qle_lt_trans _ _ _ (Qle_trans _ _ _ Piv Pstep) PltM). }
  pn7_goal_Qlt P.
Defined.

