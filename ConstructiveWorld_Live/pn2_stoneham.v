(* ========================================================================= *)
(* Mission.        Stoneham constant alpha_{2,3} = sum_{k>=1} 1/(3^k         *)
(*                 2^(3^k)) dynamical-system engine leaf.  Part 1: the       *)
(*                 partial-sum carrier s : nat -> Q with the double-         *)
(*                 exponential gap, an explicit tail bound, an explicit-     *)
(*                 modulus Cauchy theorem, and the QReal face.  Part 2:      *)
(*                 base-2 orbit mechanics x_{n+1} = (2*x_n + r_n/s_n)        *)
(*                 mod 1 on Q with the Stoneham BBP-type shift identity.     *)
(*                 Part 3: the IsNormalWithModulus statement face, the       *)
(*                 proven equidistribution-to-normality key bridge, and the  *)
(*                 deep normality core registered as an explicit             *)
(*                 uninhabited open-goal type (never claimed closed).        *)
(* Dependencies.   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,        *)
(*                 Qpower, Qabs, Qround, Lia) + C0_SetOrderQ +               *)
(*                 C0_DigitStream + C0_EquidistNormal +                      *)
(*                 pn0_carrier_toolbox.                                      *)
(* References.     Stoneham, Acta Arith. on alpha_{b,c} = sum                *)
(*                 1/(c^k b^(c^k)); Bailey, Borwein, Crandall: base-2        *)
(*                 normality of alpha via orbit equidistribution;            *)
(*                 Bailey, Crandall: the dynamical normality reduction.      *)
(* Constructivity. Zero assumption imports, zero proof abandonment, zero    *)
(*                 Prop statement faces, zero Obj.magic; the open goal is    *)
(*                 an explicit uninhabited Set type, documented as open.     *)
(* Build.          coqc -Q <sandbox root> "" pn2_stoneham.v                  *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Lia.
Require Import C0_SetOrderQ.
Require Import C0_DigitStream.
Require Import C0_EquidistNormal.
Require Import pn0_carrier_toolbox.

Open Scope Q_scope.

(* ------------------------------------------------------------------------- *)
(* 0. Local verdict-unpacking helpers (same style as the C0 leaves)          *)
(* ------------------------------------------------------------------------- *)

Ltac hyp_Zeq H P :=
  match type of H with
  | ZeqS ?x ?y => assert (P : (x = y)%Z) by (apply Z.eqb_eq; destruct H; reflexivity)
  end.

Ltac goal_ZleS_from H :=
  unfold ZleS;
  match goal with
  | |- BoolEq (Z.leb ?x ?y) true =>
      destruct (Z.leb x y) eqn:Eqg;
      [exact (booleq_refl true)
      | exfalso; apply Z.leb_le in H; rewrite H in Eqg; discriminate Eqg]
  end.

Ltac goal_ZltS_from H :=
  unfold ZltS;
  match goal with
  | |- BoolEq (Z.ltb ?x ?y) true =>
      destruct (Z.ltb x y) eqn:Eqg;
      [exact (booleq_refl true)
      | exfalso; apply Z.ltb_lt in H; rewrite H in Eqg; discriminate Eqg]
  end.

Lemma ZeqS_eq : forall x y : Z, ZeqS x y -> (x = y)%Z.
Proof. intros x y H. apply Z.eqb_eq. destruct H. reflexivity. Defined.

Lemma ZleS_le : forall x y : Z, ZleS x y -> (x <= y)%Z.
Proof. intros x y H. apply Z.leb_le. destruct H. reflexivity. Defined.

Lemma ZltS_lt : forall x y : Z, ZltS x y -> (x < y)%Z.
Proof. intros x y H. apply Z.ltb_lt. destruct H. reflexivity. Defined.

Lemma QleS_le : forall x y : Q, QleS x y -> (x <= y)%Q.
Proof. intros x y H. apply Qle_bool_iff. destruct H. reflexivity. Defined.

Lemma injZ_neq0 : forall z : Z, (0 < z)%Z -> ~ inject_Z z == 0.
Proof.
  intros z Hz.
  assert (Pq : (0 < inject_Z z)%Q) by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
  apply Qnot_eq_sym. apply Qlt_not_eq. exact Pq.
Defined.

(* Halving preserves strict positivity on Q (constant division is opaque
   to the linear solver, so bridge through multiplication by 1/2). *)
Lemma qlt_half_pos : forall e : Q, (0 < e)%Q -> QltS 0 (e / 2).
Proof.
  intros e He.
  assert (Hh : (0 < (1#2))%Q) by (unfold Qlt; cbn [Qnum Qden]; lia).
  pose proof (Qmult_lt_0_compat e (1#2) He Hh) as HP.
  assert (P : (0 < e / 2)%Q) by (unfold Qdiv; exact HP).
  goal_QltS_from P.
Defined.

(* Discrepancy-split triangle: bounds on |u1 - v1| and |u2 - v2| transfer to
   x - y whenever x - y == (u1 - u2) - (v1 - v2).  The absolute values are
   eliminated first so that the remaining step is plain order reasoning. *)
Lemma qabs_sub_split_eq : forall u1 u2 v1 v2 c x y : Q,
  x == u1 - u2 -> y == v1 - v2 ->
  (Qabs (u1 - v1) <= c)%Q -> (Qabs (u2 - v2) <= c)%Q ->
  (x - y <= c + c)%Q /\ (-(c + c) <= x - y)%Q.
Proof.
  intros u1 u2 v1 v2 c x y Hx Hy Ha Hb.
  pose proof (proj1 (Qabs_Qle_condition (u1 - v1) c) Ha) as [Ha1 Ha2].
  pose proof (proj1 (Qabs_Qle_condition (u2 - v2) c) Hb) as [Hb1 Hb2].
  assert (Ereg : ((u1 - u2) - (v1 - v2) == (u1 - v1) - (u2 - v2))%Q) by ring.
  assert (Eadd : ((u1 - v1) - (u2 - v2) == (u1 - v1) + (-(u2 - v2)))%Q) by ring.
  assert (Eneg : (-(c + c) == (- c) + (- c))%Q) by ring.
  split.
  - rewrite Hx, Hy, Ereg, Eadd.
    pose proof (Qopp_le_compat _ _ Hb1) as HB1n.
    rewrite Qopp_involutive in HB1n.
    apply Qplus_le_compat. exact Ha2. exact HB1n.
  - rewrite Hx, Hy, Ereg, Eadd, Eneg.
    pose proof (Qopp_le_compat _ _ Hb2) as HB2n.
    apply Qplus_le_compat. exact Ha1. exact HB2n.
Defined.

(* Workhorse: cross-multiplication lifts Z inequalities to Q quotient order. *)
(* Division-cancellation: (a/p) * (p * t) == a * t for p non-degenerate. *)
Lemma qmul_div_mul : forall a p t : Q, ~ (p == 0)%Q -> (a / p) * (p * t) == a * t.
Proof.
  intros a p t Hp0.
  unfold Qdiv.
  rewrite <- (Qmult_assoc a (Qinv p) (p * t)).
  rewrite (Qmult_assoc (Qinv p) p t).
  rewrite (Qmult_comm (Qinv p) p).
  rewrite (Qmult_inv_r p Hp0).
  rewrite Qmult_1_l.
  reflexivity.
Defined.

(* Swap form: (a/p) * (t * p) == a * t for p non-degenerate. *)
Lemma qmul_div_mul_swap : forall a p t : Q, ~ (p == 0)%Q -> (a / p) * (t * p) == a * t.
Proof.
  intros a p t Hp0. rewrite (Qmult_comm t p).
  apply qmul_div_mul. exact Hp0.
Defined.

(* Right-multiply cancellation: (a/p) * p == a for p non-degenerate. *)
Lemma qdiv_mul_r : forall a p : Q, ~ (p == 0)%Q -> (a / p) * p == a.
Proof.
  intros a p Hp. rewrite (Qmult_comm (a / p) p).
  apply Qmult_div_r. exact Hp.
Defined.

Lemma qquot_le_Z : forall a c p q : Z,
  (0 < p)%Z -> (0 < q)%Z -> (a * q <= c * p)%Z ->
  QleS (inject_Z a / inject_Z p) (inject_Z c / inject_Z q).
Proof.
  intros a c p q Hp Hq Hcross.
  assert (Pp : (0 < inject_Z p)%Q) by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
  assert (Pq : (0 < inject_Z q)%Q) by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
  assert (Hnp : ~ inject_Z p == 0) by (apply (injZ_neq0 p Hp)).
  assert (Hnq : ~ inject_Z q == 0) by (apply (injZ_neq0 q Hq)).
  assert (HPQ : (0 < inject_Z p * inject_Z q)%Q).
  { apply Qmult_lt_0_compat;
      [ unfold Qlt, inject_Z; cbn [Qnum Qden]; lia
      | unfold Qlt, inject_Z; cbn [Qnum Qden]; lia ]. }
  assert (HQle : (inject_Z a * inject_Z q <= inject_Z c * inject_Z p)%Q).
  { rewrite <- (inject_Z_mult a q), <- (inject_Z_mult c p).
    unfold Qle, inject_Z. cbn [Qnum Qden]. lia. }
  assert (P : (inject_Z a / inject_Z p <= inject_Z c / inject_Z q)%Q).
  { apply (Qmult_lt_0_le_reg_r (inject_Z a / inject_Z p)
             (inject_Z c / inject_Z q) (inject_Z p * inject_Z q) HPQ).
    rewrite (qmul_div_mul (inject_Z a) (inject_Z p) (inject_Z q) Hnp).
    rewrite (qmul_div_mul_swap (inject_Z c) (inject_Z q) (inject_Z p) Hnq).
    exact HQle. }
  goal_QleS_from P.
Defined.

(* Quotient-sum equality via cross-multiplication (needed once below). *)
Lemma qquot_sum_eq : forall a b c p q : Z,
  (0 < p)%Z -> (0 < q)%Z -> (a * q + b * p = c * p)%Z ->
  QeqS (inject_Z a / inject_Z p + inject_Z b / inject_Z q)
       (inject_Z c / inject_Z q).
Proof.
  intros a b c p q Hp Hq Hcross.
  assert (Hnp : ~ inject_Z p == 0) by (apply (injZ_neq0 p Hp)).
  assert (Hnq : ~ inject_Z q == 0) by (apply (injZ_neq0 q Hq)).
  assert (Hz0 : ~ (inject_Z p * inject_Z q == 0)%Q).
  { intro Hzz. apply Qmult_integral in Hzz.
    destruct Hzz as [Hz1 | Hz2]; [apply Hnp | apply Hnq];
      [ exact Hz1 | exact Hz2 ]. }
  unfold QeqS. destruct (Qeq_bool
    (inject_Z a / inject_Z p + inject_Z b / inject_Z q)
    (inject_Z c / inject_Z q)) eqn:Eb.
  - exact (booleq_refl true).
  - exfalso.
    assert (HT : ((inject_Z a / inject_Z p + inject_Z b / inject_Z q)
                  * (inject_Z p * inject_Z q)
                == (inject_Z c / inject_Z q) * (inject_Z p * inject_Z q))%Q).
    { rewrite Qmult_plus_distr_l.
      rewrite (qmul_div_mul (inject_Z a) (inject_Z p) (inject_Z q) Hnp).
      rewrite (qmul_div_mul_swap (inject_Z b) (inject_Z q) (inject_Z p) Hnq).
      rewrite (qmul_div_mul_swap (inject_Z c) (inject_Z q) (inject_Z p) Hnq).
      rewrite <- (inject_Z_mult a q), <- (inject_Z_mult b p), <- (inject_Z_mult c p).
      rewrite <- inject_Z_plus, Hcross. reflexivity. }
    assert (HJ : (((inject_Z a / inject_Z p + inject_Z b / inject_Z q)
                  * (inject_Z p * inject_Z q)) * Qinv (inject_Z p * inject_Z q)
                == ((inject_Z c / inject_Z q) * (inject_Z p * inject_Z q))
                  * Qinv (inject_Z p * inject_Z q))%Q).
    { rewrite HT. reflexivity. }
    rewrite <- (Qmult_assoc (inject_Z a / inject_Z p + inject_Z b / inject_Z q)
                   (inject_Z p * inject_Z q) (Qinv (inject_Z p * inject_Z q))) in HJ.
    rewrite <- (Qmult_assoc (inject_Z c / inject_Z q)
                   (inject_Z p * inject_Z q) (Qinv (inject_Z p * inject_Z q))) in HJ.
    rewrite (Qmult_inv_r (inject_Z p * inject_Z q) Hz0) in HJ.
    rewrite Qmult_1_r, Qmult_1_r in HJ.
    apply Qeq_bool_iff in HJ.
    rewrite HJ in Eb.
    discriminate Eb.
Defined.

Lemma qquot_pos_lt : forall a p : Z,
  (0 < a)%Z -> (0 < p)%Z -> QltS 0 (inject_Z a / inject_Z p).
Proof.
  intros a p Ha Hp.
  assert (PAq : (0 < inject_Z a)%Q) by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
  assert (PBq : (0 < inject_Z p)%Q) by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
  pose proof (Qinv_lt_0_compat (inject_Z p) PBq) as HU.
  assert (P : (0 < inject_Z a / inject_Z p)%Q).
  { unfold Qdiv. exact (Qmult_lt_0_compat (inject_Z a) (Qinv (inject_Z p)) PAq HU). }
  goal_QltS_from P.
Defined.

(* Micro-equality: a Z quotient in canonical Qmake form. *)
Lemma qmake_div_eq : forall (n : Z) (d : positive),
  QeqS (inject_Z n / inject_Z (Z.pos d)) (n # d).
Proof.
  intros n d.
  assert (P : (inject_Z n / inject_Z (Z.pos d) == (n # d))%Q).
  { unfold Qdiv, inject_Z, Qeq. cbn [Qnum Qden Qinv Qmult Pos.mul]. ring. }
  goal_QeqS_from P.
Defined.

(* Micro-equality: dyadic modulus in quotient form. *)
Lemma qpow2_neg_div_eq : forall k : N,
  QeqS (qpow2_neg k) (inject_Z 1 / inject_Z (Z.pos (Pos.shiftl 1%positive k))).
Proof.
  intro k.
  assert (P : (qpow2_neg k == inject_Z 1 / inject_Z (Z.pos (Pos.shiftl 1%positive k)))%Q).
  { unfold qpow2_neg, Qdiv, inject_Z, Qeq. cbn [Qnum Qden Qinv Qmult Pos.mul]. ring. }
  goal_QeqS_from P.
Defined.

Lemma zshiftl_pow2 : forall n : N, Z.pos (Pos.shiftl 1%positive n) = (2 ^ Z.of_N n)%Z.
Proof.
  intros [| p]; [reflexivity |].
  unfold Pos.shiftl, Z.of_N.
  induction p using Pos.peano_ind.
  - reflexivity.
  - rewrite Pos.iter_succ, Pos2Z.inj_xO, IHp, Pos2Z.inj_succ, Z.pow_succ_r by lia.
    lia.
Defined.

(* Anti-monotone dyadic modulus: bigger index, tighter bound. *)
Lemma qpow2_neg_anti_mono : forall a b : N, NleS a b -> QleS (qpow2_neg b) (qpow2_neg a).
Proof.
  intros a b Hab. hyp_Nle Hab Pab.
  assert (Pza : Z.pos (Pos.shiftl 1%positive a) = (2 ^ Z.of_N a)%Z)
    by (apply zshiftl_pow2).
  assert (Pzb : Z.pos (Pos.shiftl 1%positive b) = (2 ^ Z.of_N b)%Z)
    by (apply zshiftl_pow2).
  assert (P : (qpow2_neg b <= qpow2_neg a)%Q).
  { unfold qpow2_neg, Qle. cbn [Qnum Qden Z.mul Pos.mul]. rewrite Pza, Pzb.
    apply Z.pow_le_mono_r; [lia | apply (proj1 (N2Z.inj_le a b)); exact Pab]. }
  goal_QleS_from P.
Defined.

(* ------------------------------------------------------------------------- *)
(* 1. Series carrier: terms, partial sums, geometric gap, explicit tail      *)
(* ------------------------------------------------------------------------- *)

(* Z-side building blocks: 3^k and 2^(3^k), both via N.pow. *)
Definition sP3 (k : N) : Z := Z.of_N (N.pow 3 k).
Definition sP2 (k : N) : Z := Z.of_N (N.pow 2 (N.pow 3 k)).
Definition sD (k : N) : Z := (sP3 k * sP2 k)%Z.

Lemma sP3_pow3 : forall k : N, ZeqS (sP3 k) ((3 ^ Z.of_N k)%Z).
Proof.
  intro k. unfold sP3. rewrite (N2Z.inj_pow 3%N k).
  change (Z.of_N 3%N) with 3%Z. apply ZeqS_refl.
Defined.

Lemma sP2_pow2 : forall k : N, ZeqS (sP2 k) ((2 ^ (3 ^ Z.of_N k))%Z).
Proof.
  intro k. unfold sP2. rewrite (N2Z.inj_pow 2%N (N.pow 3 k)).
  change (Z.of_N 2%N) with 2%Z.
  rewrite (N2Z.inj_pow 3%N k). change (Z.of_N 3%N) with 3%Z.
  unfold ZeqS. rewrite Z.eqb_refl. exact (booleq_refl true).
Defined.

Lemma sP3_succ : forall k : N, ZeqS (sP3 (N.succ k)) ((3 * sP3 k)%Z).
Proof.
  intro k. unfold sP3.
  rewrite (N.pow_succ_r' 3%N k). rewrite (N2Z.inj_mul 3%N (N.pow 3 k)).
  change (Z.of_N 3%N) with 3%Z. apply ZeqS_refl.
Defined.

(* 2^(3^(k+1)) = 2^(3*3^k) = (2^(3^k))^3 as a plain triple product. *)
Lemma sP2_succ : forall k : N,
  ZeqS (sP2 (N.succ k)) ((sP2 k * (sP2 k * sP2 k))%Z).
Proof.
  intro k. unfold sP2.
  assert (E1 : (N.pow 3 (N.succ k) = (N.pow 3 k * 3)%N)).
  { rewrite (N.pow_succ_r' 3%N k). symmetry. apply N.mul_comm. }
  rewrite E1. rewrite (N.pow_mul_r 2%N (N.pow 3 k) 3%N).
  rewrite (N2Z.inj_pow (N.pow 2 (N.pow 3 k)) 3%N).
  change (Z.of_N 3%N) with 3%Z.
  change (Z.of_N (N.pow 2 (N.pow 3 k)) ^ 3%Z)%Z
    with (Z.of_N (N.pow 2 (N.pow 3 k)) ^ Z.succ 2%Z)%Z.
  rewrite (Z.pow_succ_r (Z.of_N (N.pow 2 (N.pow 3 k))) 2%Z) by lia.
  change (Z.of_N (N.pow 2 (N.pow 3 k)) ^ 2%Z)%Z
    with (Z.of_N (N.pow 2 (N.pow 3 k)) ^ Z.succ 1%Z)%Z.
  rewrite (Z.pow_succ_r (Z.of_N (N.pow 2 (N.pow 3 k))) 1%Z) by lia.
  change (Z.of_N (N.pow 2 (N.pow 3 k)) ^ 1%Z)%Z
    with (Z.of_N (N.pow 2 (N.pow 3 k)) ^ Z.succ 0%Z)%Z.
  rewrite (Z.pow_succ_r (Z.of_N (N.pow 2 (N.pow 3 k))) 0%Z) by lia.
  rewrite Z.pow_0_r. rewrite Z.mul_1_r. apply ZeqS_refl.
Defined.

Lemma zpow3_ge_succ : forall j : N, (Z.of_N j + 1 <= 3 ^ Z.of_N j)%Z.
Proof.
  intro j. induction j as [| k IH] using N.peano_rect.
  - change (Z.of_N 0%N) with 0%Z. rewrite Z.pow_0_r. lia.
  - rewrite (N2Z.inj_succ k).
    rewrite (Z.pow_succ_r 3%Z (Z.of_N k)) by lia.
    assert (HM : (3 * (Z.of_N k + 1) <= 3 * 3 ^ Z.of_N k)%Z)
      by (apply Z.mul_le_mono_nonneg_l; [lia | exact IH]).
    pose proof (N2Z.is_nonneg k). lia.
Defined.

(* 3^(k+1) >= k+3: the double exponent has linear room to spare. *)
Lemma zpow3_succ3 : forall j : N,
  (Z.of_N j + 3 <= 3 ^ Z.succ (Z.of_N j))%Z.
Proof.
  intro j. induction j as [| k IH] using N.peano_rect.
  - change (Z.of_N 0%N) with 0%Z.
    rewrite (Z.pow_succ_r 3%Z 0%Z) by lia. rewrite Z.pow_0_r. lia.
  - rewrite (N2Z.inj_succ k).
    rewrite (Z.pow_succ_r 3%Z (Z.succ (Z.of_N k))) by lia.
    assert (HM : (3 * (Z.of_N k + 3) <= 3 * 3 ^ Z.succ (Z.of_N k))%Z)
      by (apply Z.mul_le_mono_nonneg_l; [lia | exact IH]).
    pose proof (N2Z.is_nonneg k). lia.
Defined.

Lemma sP2_ge2 : forall k : N, ZleS 2 (sP2 k).
Proof.
  intro k.
  pose proof (ZeqS_eq _ _ (sP2_pow2 k)) as E.
  assert (P : (2 <= sP2 k)%Z).
  { assert (H3 : (0 < 3 ^ Z.of_N k)%Z).
    { apply Z.pow_pos_nonneg.
      - lia.
      - apply (proj1 (N2Z.inj_le 0%N k)). apply N.le_0_l. }
    rewrite E. assert (Hpow1 : (2 = (2 ^ 1))%Z) by reflexivity.
    rewrite Hpow1 at 1. apply Z.pow_le_mono_r; lia. }
  goal_ZleS_from P.
Defined.

Lemma sD_pos : forall k : N, ZltS 0 (sD k).
Proof.
  intro k. unfold sD.
  pose proof (ZleS_le _ _ (sP2_ge2 k)) as P2.
  assert (P3 : (0 < sP3 k)%Z).
  { pose proof (ZeqS_eq _ _ (sP3_pow3 k)) as E. rewrite E.
    pose proof (Z.pow_pos_nonneg 3%Z (Z.of_N k) ltac:(lia)
      ltac:(apply (proj1 (N2Z.inj_le 0%N k)); apply N.le_0_l)). lia. }
  assert (Pm : (1 * sP2 k <= sP3 k * sP2 k)%Z)
    by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (Hlt : (0 < sP3 k * sP2 k)%Z) by lia.
  goal_ZltS_from Hlt.
Defined.

(* The double-exponential gap: the next term's denominator multiplier is at
   least 12, since 3 * 2^(2*3^k) >= 12 as 2^(3^k) >= 2. *)
Lemma sD_succ_ge : forall k : N, ZleS (12 * sD k) (sD (N.succ k)).
Proof.
  intro k.
  pose proof (ZeqS_eq _ _ (sP3_succ k)) as E3.
  pose proof (ZeqS_eq _ _ (sP2_succ k)) as E2.
  assert (PD : sD (N.succ k) = (3 * sP3 k * (sP2 k * (sP2 k * sP2 k)))%Z).
  { unfold sD. rewrite E3, E2. ring. }
  pose proof (ZleS_le _ _ (sP2_ge2 k)) as P2.
  assert (HA : (4 * sP2 k <= sP2 k * (sP2 k * sP2 k))%Z).
  { assert (H1 : (2 * sP2 k <= sP2 k * sP2 k)%Z)
      by (apply Z.mul_le_mono_nonneg_r; lia).
    assert (H2 : (2 * (2 * sP2 k) <= sP2 k * (2 * sP2 k))%Z)
      by (apply Z.mul_le_mono_nonneg_r; lia).
    assert (H3 : (sP2 k * (2 * sP2 k) <= sP2 k * (sP2 k * sP2 k))%Z)
      by (apply Z.mul_le_mono_nonneg_l; lia).
    lia. }
  pose proof (ZltS_lt _ _ (sD_pos k)) as P0.
  assert (P3p : (0 < sP3 k)%Z).
  { pose proof (ZeqS_eq _ _ (sP3_pow3 k)) as E3p. rewrite E3p.
    pose proof (Z.pow_pos_nonneg 3%Z (Z.of_N k) ltac:(lia)
      ltac:(apply (proj1 (N2Z.inj_le 0%N k)); apply N.le_0_l)). lia. }
  assert (Step1 : (12 * (sP3 k * sP2 k) <= (12 * sP3 k) * sP2 k)%Z) by lia.
  assert (Step2 : ((12 * sP3 k) * sP2 k <= ((3 * sP3 k) * 4) * sP2 k)%Z)
    by (apply Z.mul_le_mono_nonneg_r; [lia | lia]).
  pose proof P0. pose proof P2. pose proof P3p.
  assert (Step3 : (((3 * sP3 k) * 4) * sP2 k
                   <= 3 * sP3 k * (sP2 k * (sP2 k * sP2 k)))%Z).
  { assert (Eassoc : (((3 * sP3 k) * 4) * sP2 k
                      = (3 * sP3 k) * (4 * sP2 k))%Z) by ring.
    apply (Z.le_trans _ ((3 * sP3 k) * (4 * sP2 k))).
    - rewrite Eassoc. apply Z.le_refl.
    - apply Z.mul_le_mono_nonneg_l; [lia | exact HA]. }
  assert (Pfin : (12 * sD k <= sD (N.succ k))%Z).
  { rewrite PD. unfold sD. lia. }
  goal_ZleS_from Pfin.
Defined.

(* Lower bound: 11 * D(k+1) >= 12 * 2^e whenever e <= 3^k. *)
Lemma sD_11_ge : forall (k : N) (e : Z),
  (0 <= e)%Z -> (Z.succ e <= 3 ^ Z.of_N k)%Z ->
  (12 * 2 ^ e <= 11 * sD (N.succ k))%Z.
Proof.
  intros k e He0 He.
  pose proof (ZeqS_eq _ _ (sP3_succ k)) as E3.
  pose proof (ZeqS_eq _ _ (sP2_succ k)) as E2.
  pose proof (ZeqS_eq _ _ (sP2_pow2 k)) as E2p.
  pose proof (ZleS_le _ _ (sP2_ge2 k)) as P2.
  assert (HD0 : sD (N.succ k) = (3 * sP3 k * (sP2 k * (sP2 k * sP2 k)))%Z).
  { unfold sD. rewrite E3, E2. ring. }
  rewrite HD0.
  assert (P1 : (1 <= 3 * sP3 k)%Z).
  { pose proof (ZeqS_eq _ _ (sP3_pow3 k)) as E3p. rewrite E3p.
    pose proof (Z.pow_pos_nonneg 3%Z (Z.of_N k) ltac:(lia)
      ltac:(apply (proj1 (N2Z.inj_le 0%N k)); apply N.le_0_l)). lia. }
  assert (Hs : (2 ^ Z.succ e = 2 * 2 ^ e)%Z) by (apply Z.pow_succ_r; lia).
  assert (HPa : (2 * 2 ^ e <= sP2 k)%Z).
  { rewrite E2p. rewrite <- Hs. apply Z.pow_le_mono_r; lia. }
  assert (HB : (8 * 2 ^ e <= sP2 k * (sP2 k * sP2 k))%Z).
  { assert (N1 : (1 <= 2 ^ e)%Z).
    { assert (Hpow0 : (1 = (2 ^ 0))%Z) by reflexivity.
      rewrite Hpow0 at 1. apply Z.pow_le_mono_r; lia. }
    assert (L1 : (2 * sP2 k <= sP2 k * sP2 k)%Z)
      by (apply Z.mul_le_mono_nonneg_r; lia).
    assert (L8 : (8 * 2 ^ e <= (2 * 2 ^ e) * (2 * sP2 k))%Z).
    { assert (X1 : (4 * (2 * 2 ^ e) <= (2 * sP2 k) * (2 * 2 ^ e))%Z)
        by (apply Z.mul_le_mono_nonneg_r; [lia | lia]).
      lia. }
    assert (LA : ((2 * 2 ^ e) * (2 * sP2 k) <= sP2 k * (2 * sP2 k))%Z)
      by (apply Z.mul_le_mono_nonneg_r; [lia | exact HPa]).
    assert (LB : (sP2 k * (2 * sP2 k) <= sP2 k * (sP2 k * sP2 k))%Z)
      by (apply Z.mul_le_mono_nonneg_l; [lia | exact L1]).
    apply (Z.le_trans _ ((2 * 2 ^ e) * (2 * sP2 k))).
    - exact L8.
    - apply (Z.le_trans _ (sP2 k * (2 * sP2 k))).
      + exact LA.
      + exact LB. }
  assert (HA0 : (0 <= sP2 k * (sP2 k * sP2 k))%Z).
  { assert (HA0a : (0 <= sP2 k * sP2 k)%Z).
    { change (0%Z) with ((0 * sP2 k)%Z).
      apply Z.mul_le_mono_nonneg_r; lia. }
    change (0%Z) with ((0 * sP2 k)%Z).
    rewrite (Z.mul_comm (sP2 k) (sP2 k * sP2 k)).
    apply Z.mul_le_mono_nonneg_r; lia. }
  assert (HSS0 : (0 <= sP2 k * (sP2 k * sP2 k))%Z) by exact HA0.
  assert (HX : (8 * 2 ^ e <= (3 * sP3 k) * (sP2 k * (sP2 k * sP2 k)))%Z).
  { assert (HX0 : (1 * (sP2 k * (sP2 k * sP2 k))
                 <= (3 * sP3 k) * (sP2 k * (sP2 k * sP2 k)))%Z)
      by (apply Z.mul_le_mono_nonneg_r; [exact HSS0 | exact P1]).
    lia. }
  lia.
Defined.

(* Exact ratio face: t_{k+1} = t_k / (3 * 2^(2*3^k)). *)
Lemma stoneham_term_ratio : forall k : N,
  QeqS (inject_Z 1 / inject_Z (sD (N.succ k)))
       (inject_Z 1 / inject_Z (sD k) / inject_Z ((3 * sP2 k * sP2 k)%Z)).
Proof.
  intro k.
  pose proof (ZeqS_eq _ _ (sP3_succ k)) as E3.
  pose proof (ZeqS_eq _ _ (sP2_succ k)) as E2.
  assert (HC : sD (N.succ k) = (sD k * (3 * sP2 k * sP2 k))%Z).
  { unfold sD. rewrite E3, E2. ring. }
  assert (P : (inject_Z 1 / inject_Z (sD (N.succ k))
            == inject_Z 1 / inject_Z (sD k) / inject_Z ((3 * sP2 k * sP2 k)%Z))%Q).
  { rewrite HC.
    rewrite (inject_Z_mult (sD k) ((3 * sP2 k * sP2 k)%Z)).
    unfold Qdiv. rewrite Qinv_mult_distr. ring. }
  goal_QeqS_from P.
Defined.

(* Q face of the geometric decay: t_{k+1} <= t_k / 12. *)
Lemma stoneham_decay : forall k : N,
  QleS (inject_Z 1 / inject_Z (sD (N.succ k)))
       (inject_Z 1 / inject_Z ((12 * sD k)%Z)).
Proof.
  intro k.
  pose proof (ZltS_lt _ _ (sD_pos (N.succ k))) as P0.
  assert (Pden : (0 < 12 * sD k)%Z).
  { pose proof (ZltS_lt _ _ (sD_pos k)) as Hk0. lia. }
  pose proof (ZleS_le _ _ (sD_succ_ge k)) as PG.
  apply (qquot_le_Z 1 1 (sD (N.succ k))%Z (12 * sD k)%Z P0 Pden). lia.
Defined.

(* Stoneham term t_k = 1/(3^k * 2^(3^k)) in quotient-normal form. *)
Definition stoneham_term (k : N) : Q := inject_Z 1 / inject_Z (sD k).

Lemma stoneham_term_pos : forall k : N, QltS 0 (stoneham_term k).
Proof.
  intro k.
  assert (Pq : (0 < inject_Z (sD k))%Q)
    by (unfold Qlt, inject_Z; cbn [Qnum Qden];
        pose proof (ZltS_lt _ _ (sD_pos k)); lia).
  pose proof (Qinv_lt_0_compat (inject_Z (sD k)) Pq) as Hinv.
  assert (P : (0 < stoneham_term k)%Q).
  { unfold stoneham_term. unfold Qdiv.
    change (inject_Z 1%Z) with 1%Q.
    rewrite Qmult_1_l. exact Hinv. }
  goal_QltS_from P.
Defined.

(* Partial sum carrier s(n) = sum_{j=1}^{n} t_j (peano recursion over N). *)
Definition stoneham_sumN (n : N) : Q :=
  N.peano_rect (fun _ => Q) 0%Q
    (fun k acc => acc + stoneham_term (N.succ k)) n.

(* Ask-face carrier: s : nat -> Q. *)
Definition StonehamS (n : nat) : Q := stoneham_sumN (N.of_nat n).

Lemma stoneham_sum_succ : forall n : N,
  QeqS (stoneham_sumN (N.succ n)) (stoneham_sumN n + stoneham_term (N.succ n)).
Proof.
  intro n.
  assert (P : (stoneham_sumN (N.succ n)
            == stoneham_sumN n + stoneham_term (N.succ n))%Q).
  { unfold stoneham_sumN. rewrite N.peano_rect_succ. cbn beta. reflexivity. }
  goal_QeqS_from P.
Defined.

(* Finite tail: sum_{i<J} t_{q+1+i}. *)
Definition stoneham_tailfrom (q : N) (J : N) : Q :=
  N.peano_rect (fun _ => Q) 0%Q
    (fun i acc => acc + stoneham_term (q + N.succ i)) J.

Lemma stoneham_tailfrom_succ : forall q j : N,
  QeqS (stoneham_tailfrom q (N.succ j))
       (stoneham_tailfrom q j + stoneham_term (q + N.succ j)).
Proof.
  intros q j.
  assert (P : (stoneham_tailfrom q (N.succ j)
            == stoneham_tailfrom q j + stoneham_term (q + N.succ j))%Q).
  { unfold stoneham_tailfrom. rewrite N.peano_rect_succ. cbn beta. reflexivity. }
  goal_QeqS_from P.
Defined.

Lemma stoneham_tailfrom_nonneg : forall q J : N, QleS 0 (stoneham_tailfrom q J).
Proof.
  intros q J. induction J as [| i IH] using N.peano_rect.
  - assert (Pz : (stoneham_tailfrom q 0%N == 0)%Q) by reflexivity.
    change (stoneham_tailfrom q 0%N) with 0%Q. apply QleS_refl.
  - pose proof (stoneham_tailfrom_succ q i) as D.
    pose proof (stoneham_term_pos (q + N.succ i)) as TP.
    hyp_Qle IH PIH. hyp_Qlt TP Pt.
    assert (P0 : (0 <= stoneham_tailfrom q (N.succ i))%Q).
    { pose proof (ctb_qeqs_elim _ _ D) as PDq. rewrite PDq.
      pose proof (Qlt_le_weak 0%Q (stoneham_term (q + N.succ i)) Pt) as Ptle.
      pose proof (Qplus_le_compat 0%Q (stoneham_tailfrom q i)
                    (stoneham_term (q + N.succ i)) (stoneham_term (q + N.succ i))
                    PIH (Qle_refl (stoneham_term (q + N.succ i)))) as PL.
      apply (Qle_trans _ (0%Q + stoneham_term (q + N.succ i))).
      - rewrite Qplus_0_l. exact Ptle.
      - exact PL. }
    goal_QleS_from P0.
Defined.

(* Sum decomposition: s(p + J) = s(p) + tail(p, J). *)
Lemma stoneham_sum_decomp : forall p J : N,
  QeqS (stoneham_sumN (p + J)) (stoneham_sumN p + stoneham_tailfrom p J).
Proof.
  intros p J. induction J as [| j IH] using N.peano_rect.
  - rewrite N.add_0_r.
    change (stoneham_tailfrom p 0%N) with 0%Q.
    apply ctb_qeqs_intro. ring.
  - rewrite N.add_succ_r.
    pose proof (stoneham_sum_succ (p + j)) as SS. hyp_QeqS SS Ess.
    pose proof (stoneham_tailfrom_succ p j) as DT. hyp_QeqS DT PDT.
    assert (Ej : (p + N.succ j = N.succ (p + j))%N)
      by (rewrite N.add_succ_r; reflexivity).
    rewrite Ej in PDT.
    hyp_QeqS IH PIH.
    assert (P : (stoneham_sumN (N.succ (p + j))
              == stoneham_sumN p + stoneham_tailfrom p (N.succ j))%Q).
    { rewrite Ess, PIH, PDT. ring. }
    goal_QeqS_from P.
Defined.

(* Shifted telescoping: tail(q, j+1) = t_{q+1} + tail(q+1, j). *)
Lemma stoneham_tailfrom_shift : forall q j : N,
  QeqS (stoneham_tailfrom q (N.succ j))
       (stoneham_term (N.succ q) + stoneham_tailfrom (N.succ q) j).
Proof.
  intros q j. induction j as [| i IH] using N.peano_rect.
  - assert (P0 : (stoneham_tailfrom q (N.succ 0%N)
               == stoneham_term (N.succ q) + stoneham_tailfrom (N.succ q) 0%N)%Q).
    { unfold stoneham_tailfrom. rewrite N.peano_rect_succ. cbn beta.
      change (N.peano_rect (fun _ => Q) 0%Q
                (fun i acc => acc + stoneham_term (q + N.succ i)) 0%N) with 0%Q.
      change (N.peano_rect (fun _ => Q) 0%Q
                (fun i acc => acc + stoneham_term (N.succ q + N.succ i)) 0%N) with 0%Q.
      rewrite N.add_succ_r, N.add_0_r. rewrite Qplus_0_l, Qplus_0_r. apply Qeq_refl. }
    goal_QeqS_from P0.
  - pose proof (stoneham_tailfrom_succ q (N.succ i)) as D1. hyp_QeqS D1 PD1.
    pose proof (stoneham_tailfrom_succ (N.succ q) i) as D2. hyp_QeqS D2 PD2.
    hyp_QeqS IH PIH.
    assert (Ej : (N.succ q + N.succ i = q + N.succ (N.succ i))%N) by lia.
    assert (P : (stoneham_tailfrom q (N.succ (N.succ i))
              == stoneham_term (N.succ q) + stoneham_tailfrom (N.succ q) (N.succ i))%Q).
    { rewrite PD1, PIH, PD2, Ej. ring. }
    goal_QeqS_from P.
Defined.

(* Master geometric tail bound: tail(q, J) <= (12/11) * t_{q+1}. *)
Lemma stoneham_tailfrom_bound : forall J q : N,
  QleS (stoneham_tailfrom q J)
       (inject_Z 12 / inject_Z ((11 * sD (N.succ q))%Z)).
Proof.
  intros J. induction J as [| j IH] using N.peano_rect; intros q.
  - assert (Pz : (stoneham_tailfrom q 0%N == 0)%Q) by reflexivity.
    change (stoneham_tailfrom q 0%N) with 0%Q.
    pose proof (ZltS_lt _ _ (sD_pos (N.succ q))) as PDs.
    assert (Pden : (0 < 11 * sD (N.succ q))%Z).
    { assert (H1 : (1 * sD (N.succ q) <= 11 * sD (N.succ q))%Z)
        by (apply Z.mul_le_mono_nonneg_r; [lia | lia]).
      lia. }
    assert (PB : (0 <= inject_Z 12 / inject_Z ((11 * sD (N.succ q))%Z))%Q).
    { assert (Pdenq : (0 < inject_Z ((11 * sD (N.succ q))%Z))%Q)
        by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
      assert (Hn : ~ inject_Z ((11 * sD (N.succ q))%Z) == 0)
        by (apply (injZ_neq0 _ Pden)).
      apply (Qmult_lt_0_le_reg_r 0
        (inject_Z 12 / inject_Z ((11 * sD (N.succ q))%Z))
        (inject_Z ((11 * sD (N.succ q))%Z)) Pdenq).
      rewrite Qmult_0_l.
      rewrite (qdiv_mul_r (inject_Z 12) (inject_Z ((11 * sD (N.succ q))%Z)) Hn).
      unfold Qle, inject_Z. cbn [Qnum Qden]. lia. }
    goal_QleS_from PB.
  - pose proof (stoneham_tailfrom_shift q j) as D1. hyp_QeqS D1 PD1.
    unfold stoneham_term in PD1.
    pose proof (IH (N.succ q)) as IHq. hyp_Qle IHq PIHq.
    pose proof (ZltS_lt _ _ (sD_pos (N.succ (N.succ q)))) as P0b.
    pose proof (ZltS_lt _ _ (sD_pos (N.succ q))) as P0a.
    pose proof (ZleS_le _ _ (sD_succ_ge (N.succ q))) as PG.
    assert (HZF : QleS (inject_Z 12 / inject_Z ((11 * sD (N.succ (N.succ q)))%Z))
                       (inject_Z 1 / inject_Z ((11 * sD (N.succ q))%Z))).
    { assert (Hcross : (12 * (11 * sD (N.succ q))
                        <= 1 * (11 * sD (N.succ (N.succ q))))%Z) by lia.
      apply (qquot_le_Z 12 1 (11 * sD (N.succ (N.succ q)))%Z
                        (11 * sD (N.succ q))%Z ltac:(lia) ltac:(lia) Hcross). }
    hyp_Qle HZF PZF.
    assert (Pden11 : (0 < 11 * sD (N.succ q))%Z).
    { assert (H1 : (1 * sD (N.succ q) <= 11 * sD (N.succ q))%Z)
        by (apply Z.mul_le_mono_nonneg_r; [lia | lia]).
      lia. }
    assert (Hcross2 : (1 * (11 * sD (N.succ q)) + 1 * sD (N.succ q)
                       = 12 * sD (N.succ q))%Z) by lia.
    pose proof (qquot_sum_eq 1 1 12 (sD (N.succ q)) (11 * sD (N.succ q))%Z
                             P0a Pden11 Hcross2) as HID. hyp_QeqS HID PHID.
    assert (PB : (stoneham_tailfrom q (N.succ j)
               <= inject_Z 12 / inject_Z ((11 * sD (N.succ q))%Z))%Q).
    { rewrite PD1.
      pose proof (Qplus_le_compat
                    (inject_Z 1 / inject_Z (sD (N.succ q)))
                    (inject_Z 1 / inject_Z (sD (N.succ q)))
                    (stoneham_tailfrom (N.succ q) j)
                    (inject_Z 12 / inject_Z ((11 * sD (N.succ (N.succ q)))%Z))
                    (Qle_refl (inject_Z 1 / inject_Z (sD (N.succ q)))) PIHq) as P1.
      pose proof (Qplus_le_compat
                    (inject_Z 1 / inject_Z (sD (N.succ q)))
                    (inject_Z 1 / inject_Z (sD (N.succ q)))
                    (inject_Z 12 / inject_Z ((11 * sD (N.succ (N.succ q)))%Z))
                    (inject_Z 1 / inject_Z ((11 * sD (N.succ q))%Z))
                    (Qle_refl (inject_Z 1 / inject_Z (sD (N.succ q)))) PZF) as P2.
      apply (Qle_trans
               _ (inject_Z 1 / inject_Z (sD (N.succ q))
                  + inject_Z 12 / inject_Z ((11 * sD (N.succ (N.succ q)))%Z))).
      - exact P1.
      - apply (Qle_trans
               _ (inject_Z 1 / inject_Z (sD (N.succ q))
                  + inject_Z 1 / inject_Z ((11 * sD (N.succ q))%Z))).
        + exact P2.
        + apply (proj2 (Qle_lteq _ _)). right. exact PHID. }
    goal_QleS_from PB.
Defined.

(* One-sided sub-lemma: |s(n) - s(m)| with m >= n, bounded by (12/11)*t_{n+1}. *)
Lemma stoneham_sum_sub_le : forall n m : N, NleS n m ->
  QleS (Qabs (stoneham_sumN n - stoneham_sumN m))
       (inject_Z 12 / inject_Z ((11 * sD (N.succ n))%Z)).
Proof.
  intros n m Hnm. hyp_Nle Hnm Pnm.
  assert (E2 : (n + (m - n) = m)%N).
  { rewrite N.add_comm. apply N.sub_add. exact Pnm. }
  pose proof (stoneham_sum_decomp n (m - n)) as SD.
  rewrite E2 in SD. hyp_QeqS SD PSD.
  pose proof (stoneham_tailfrom_nonneg n (m - n)) as Hnn. hyp_Qle Hnn PX.
  pose proof (stoneham_tailfrom_bound (m - n) n) as HB. hyp_Qle HB PB.
  assert (Hup : (stoneham_sumN n - stoneham_sumN m
              <= inject_Z 12 / inject_Z ((11 * sD (N.succ n))%Z))%Q).
  { rewrite PSD.
    assert (Esm : (stoneham_sumN n - (stoneham_sumN n + stoneham_tailfrom n (m - n))
                == - (stoneham_tailfrom n (m - n)))%Q) by ring.
    rewrite Esm.
    apply (Qle_trans _ 0%Q).
    - exact (Qopp_le_compat _ _ PX).
    - apply (Qle_trans _ (stoneham_tailfrom n (m - n))).
      + exact PX.
      + exact PB. }
  assert (Hlow : (-(inject_Z 12 / inject_Z ((11 * sD (N.succ n))%Z))
              <= stoneham_sumN n - stoneham_sumN m)%Q).
  { rewrite PSD.
    assert (Esm2 : (stoneham_sumN n - (stoneham_sumN n + stoneham_tailfrom n (m - n))
                == - (stoneham_tailfrom n (m - n)))%Q) by ring.
    rewrite Esm2.
    exact (Qopp_le_compat _ _ PB). }
  assert (P : QleS (Qabs (stoneham_sumN n - stoneham_sumN m))
                   (inject_Z 12 / inject_Z ((11 * sD (N.succ n))%Z))).
  { pose proof (proj2 (Qabs_Qle_condition (stoneham_sumN n - stoneham_sumN m)
                        (inject_Z 12 / inject_Z ((11 * sD (N.succ n))%Z)))
                        (conj Hlow Hup)) as PABp.
    goal_QleS_from PABp. }
  exact P.
Defined.

(* Bridge from the tail bound to the eps-face: 12/(11 D(n+1)) <= eps for
   n >= size(Qden eps), using 3^k >= k+1 and dd < 2^size(dd). *)
Lemma stoneham_chain_to_eps : forall (dn : Z) (dd : positive) (n : N),
  (1 <= dn)%Z -> (Z.pos dd < 2 ^ Z.pos (Pos.size dd))%Z ->
  (Z.pos (Pos.size dd) <= Z.of_N n)%Z ->
  QleS (inject_Z 12 / inject_Z ((11 * sD (N.succ n))%Z)) (dn # dd).
Proof.
  intros dn dd n Hdn Psz PnN.
  pose proof (zpow3_ge_succ n) as P3g.
  pose proof (N2Z.is_nonneg n) as Hnn.
  assert (Pmod : (Z.pos (Pos.size dd) <= 3 ^ Z.of_N n)%Z) by lia.
  pose proof (sD_11_ge n (Z.pos (Pos.size dd))
                        ltac:(pose proof (Pos2Z.is_pos (Pos.size dd)); lia)
                        ltac:(lia)) as HB.
  assert (PD : (0 < 11 * sD (N.succ n))%Z).
  { assert (H1 : (1 * sD (N.succ n) <= 11 * sD (N.succ n))%Z)
      by (apply Z.mul_le_mono_nonneg_r;
          [pose proof (ZltS_lt _ _ (sD_pos (N.succ n))); lia | lia]).
    lia. }
  assert (Pq2 : (0 < 2 ^ Z.pos (Pos.size dd))%Z)
    by (apply Z.pow_pos_nonneg;
        [lia | pose proof (Pos2Z.is_pos (Pos.size dd)); lia]).
  assert (Hcross : (12 * 2 ^ Z.pos (Pos.size dd) <= 1 * (11 * sD (N.succ n)))%Z)
    by lia.
  pose proof (qquot_le_Z 12 1 (11 * sD (N.succ n))%Z (2 ^ Z.pos (Pos.size dd))
                         PD Pq2 Hcross) as T2.
  assert (Hcross2 : (1 * Z.pos dd <= dn * 2 ^ Z.pos (Pos.size dd))%Z).
  { assert (M1 : (1 * (2 ^ Z.pos (Pos.size dd))
                 <= dn * (2 ^ Z.pos (Pos.size dd)))%Z)
      by (apply Z.mul_le_mono_nonneg_r; [lia | exact Hdn]).
    lia. }
  pose proof (qquot_le_Z 1 dn (2 ^ Z.pos (Pos.size dd)) (Z.pos dd)
                         Pq2 (Pos2Z.is_pos dd) Hcross2) as T3.
  pose proof (qmake_div_eq dn dd) as MD. hyp_QeqS MD PMD.
  pose proof (QleS_le _ _ T3) as T3p. rewrite PMD in T3p.
  assert (Pfin : (inject_Z 12 / inject_Z ((11 * sD (N.succ n))%Z) <= (dn # dd))%Q)
    by exact (Qle_trans _ _ _ (QleS_le _ _ T2) T3p).
  goal_QleS_from Pfin.
Defined.

(* Explicit-modulus Cauchy theorem, N-indexed engine face. *)
Definition stoneham_cauchy_modulusN (eps : Q) : N := N.pos (Pos.size (Qden eps)).

Lemma stoneham_sum_cauchyN : forall eps : Q, QltS 0 eps ->
  forall n m : N,
    NleS (stoneham_cauchy_modulusN eps) n ->
    NleS (stoneham_cauchy_modulusN eps) m ->
    QleS (Qabs (stoneham_sumN n - stoneham_sumN m)) eps.
Proof.
  intros eps Heps n m Hn Hm.
  destruct eps as [dn dd].
  assert (Pdn : (1 <= dn)%Z).
  { hyp_Qlt Heps Peps. unfold Qlt, inject_Z in Peps.
    cbn [Qnum Qden] in Peps. lia. }
  assert (Psz : (Z.pos dd < 2 ^ Z.pos (Pos.size dd))%Z).
  { pose proof (Pos.size_gt dd) as Hgt.
    apply Pos.ltb_lt in Hgt. rewrite Pos2Z.inj_ltb in Hgt.
    apply Z.ltb_lt in Hgt. rewrite Pos2Z.inj_pow in Hgt. exact Hgt. }
  unfold stoneham_cauchy_modulusN in Hn, Hm. cbn [Qden] in Hn, Hm.
  assert (PnN : (Z.pos (Pos.size dd) <= Z.of_N n)%Z)
    by (hyp_Nle Hn Hnle;
        apply (proj1 (N2Z.inj_le (N.pos (Pos.size dd)) n)); exact Hnle).
  assert (PmN : (Z.pos (Pos.size dd) <= Z.of_N m)%Z)
    by (hyp_Nle Hm Hmle;
        apply (proj1 (N2Z.inj_le (N.pos (Pos.size dd)) m)); exact Hmle).
  destruct (NleS_dec n m) as [Hle | Hlt].
  - pose proof (stoneham_sum_sub_le n m Hle) as D1.
    pose proof (stoneham_chain_to_eps dn dd n Pdn Psz PnN) as CH.
    exact (QleS_trans _ _ _ D1 CH).
  - pose proof (NltS_leS m n Hlt) as Hml.
    pose proof (stoneham_sum_sub_le m n Hml) as D1m.
    pose proof (stoneham_chain_to_eps dn dd m Pdn Psz PmN) as CH.
    pose proof (QleS_le _ _ D1m) as D1mp.
    pose proof (proj1 (Qabs_Qle_condition (stoneham_sumN m - stoneham_sumN n)
                        (inject_Z 12 / inject_Z ((11 * sD (N.succ m))%Z)))
                        D1mp) as D1c.
    destruct D1c as [Dc1 Dc2].
    assert (Eneg : (stoneham_sumN n - stoneham_sumN m
                == - (stoneham_sumN m - stoneham_sumN n))%Q) by ring.
    assert (Hfl1 : (-(inject_Z 12 / inject_Z ((11 * sD (N.succ m))%Z))
                 <= stoneham_sumN n - stoneham_sumN m)%Q).
    { rewrite Eneg. exact (Qopp_le_compat _ _ Dc2). }
    assert (Hfl2 : (stoneham_sumN n - stoneham_sumN m
                 <= inject_Z 12 / inject_Z ((11 * sD (N.succ m))%Z))%Q).
    { rewrite Eneg.
      pose proof (Qopp_le_compat _ _ Dc1) as Hn1.
      rewrite Qopp_involutive in Hn1. exact Hn1. }
    pose proof (proj2 (Qabs_Qle_condition (stoneham_sumN n - stoneham_sumN m)
                        (inject_Z 12 / inject_Z ((11 * sD (N.succ m))%Z)))
                        (conj Hfl1 Hfl2)) as PabsP.
    apply (QleS_trans _ (inject_Z 12 / inject_Z ((11 * sD (N.succ m))%Z))).
    { goal_QleS_from PabsP. }
    exact CH.
Defined.

(* Ask-face Cauchy theorem on s : nat -> Q with explicit modulus. *)
Definition stoneham_cauchy_modulus (eps : Q) : nat :=
  N.to_nat (stoneham_cauchy_modulusN eps).

Lemma Nofnat_le : forall a b : nat, (a <= b)%nat -> NleS (N.of_nat a) (N.of_nat b).
Proof.
  intros a b. induction b as [| b' IH]; intro H.
  - assert (Ha : a = 0%nat) by lia. rewrite Ha. apply NleS_refl.
  - destruct (Nat.eq_dec a (S b')) as [Heq | Hne].
    + rewrite Heq. apply NleS_refl.
    + assert (Hab : (a <= b')%nat) by lia.
      apply (NleS_trans (N.of_nat a) (N.of_nat b') (N.of_nat (S b'))).
      * apply IH. exact Hab.
      * apply Nle_le_NleS.
        rewrite Nat2N.inj_succ.
        apply N.le_succ_diag_r.
Defined.

Lemma natmod_bridge : forall (X : N) (n : nat),
  NatLeS (N.to_nat X) n -> NleS X (N.of_nat n).
Proof.
  intros X n H.
  assert (Pn : (N.to_nat X <= n)%nat) by (apply Nat.leb_le; destruct H; reflexivity).
  assert (P1 : NleS (N.of_nat (N.to_nat X)) (N.of_nat n)) by (apply Nofnat_le; exact Pn).
  rewrite N2Nat.id in P1. exact P1.
Defined.

Theorem stoneham_sum_cauchy : forall eps : Q, QltS 0 eps ->
  forall n m : nat,
    NatLeS (stoneham_cauchy_modulus eps) n ->
    NatLeS (stoneham_cauchy_modulus eps) m ->
    QleS (Qabs (StonehamS n - StonehamS m)) eps.
Proof.
  intros eps Heps n m Hn Hm.
  pose proof (stoneham_sum_cauchyN eps Heps (N.of_nat n) (N.of_nat m)
    (natmod_bridge (stoneham_cauchy_modulusN eps) n Hn)
    (natmod_bridge (stoneham_cauchy_modulusN eps) m Hm)) as D.
  exact D.
Defined.

(* QReal face: alpha_{2,3} as a constructive Cauchy real with dyadic modulus. *)
Lemma stoneham_alpha_cauchy : forall k m : N, NleS k m ->
  QleS (Qabs (stoneham_sumN k - stoneham_sumN m)) (qpow2_neg k).
Proof.
  intros k m Hkm. destruct (NleS_dec k m) as [Hle | Hlt].
  - pose proof (stoneham_sum_sub_le k m Hle) as D1.
    pose proof (zshiftl_pow2 k) as Hsh.
    assert (Pprem : (Z.succ (Z.of_N k) <= 3 ^ Z.of_N k)%Z)
      by (pose proof (zpow3_ge_succ k); lia).
    pose proof (sD_11_ge k (Z.of_N k)
                          (N2Z.is_nonneg k) Pprem) as HB.
    assert (PD : (0 < 11 * sD (N.succ k))%Z).
    { assert (H1 : (1 * sD (N.succ k) <= 11 * sD (N.succ k))%Z)
        by (apply Z.mul_le_mono_nonneg_r;
            [pose proof (ZltS_lt _ _ (sD_pos (N.succ k))); lia | lia]).
      lia. }
    assert (Pq2 : (0 < Z.pos (Pos.shiftl 1%positive k))%Z) by apply Pos2Z.is_pos.
    assert (Hcross : (12 * Z.pos (Pos.shiftl 1%positive k)
                      <= 1 * (11 * sD (N.succ k)))%Z).
    { rewrite Hsh. pose proof HB. lia. }
    pose proof (qquot_le_Z 12 1 (11 * sD (N.succ k))%Z
                           (Z.pos (Pos.shiftl 1%positive k)) PD Pq2 Hcross) as T2.
    pose proof (qpow2_neg_div_eq k) as EQ2. hyp_QeqS EQ2 PEQ.
    pose proof (QleS_le _ _ D1) as D1p.
    pose proof (QleS_le _ _ T2) as T2p. rewrite <- PEQ in T2p.
    assert (Pfin : (Qabs (stoneham_sumN k - stoneham_sumN m) <= qpow2_neg k)%Q)
      by exact (Qle_trans _ _ _ D1p T2p).
    goal_QleS_from Pfin.
  - pose proof (NltS_leS m k Hlt) as Hmk.
    pose proof (stoneham_sum_sub_le m k Hmk) as D1m.
    pose proof (zshiftl_pow2 m) as Hsh.
    assert (Pprem : (Z.succ (Z.of_N m) <= 3 ^ Z.of_N m)%Z)
      by (pose proof (zpow3_ge_succ m); lia).
    pose proof (sD_11_ge m (Z.of_N m)
                          (N2Z.is_nonneg m) Pprem) as HB.
    assert (PD : (0 < 11 * sD (N.succ m))%Z).
    { assert (H1 : (1 * sD (N.succ m) <= 11 * sD (N.succ m))%Z)
        by (apply Z.mul_le_mono_nonneg_r;
            [pose proof (ZltS_lt _ _ (sD_pos (N.succ m))); lia | lia]).
      lia. }
    assert (Pq2 : (0 < Z.pos (Pos.shiftl 1%positive m))%Z) by apply Pos2Z.is_pos.
    assert (Hcross : (12 * Z.pos (Pos.shiftl 1%positive m)
                      <= 1 * (11 * sD (N.succ m)))%Z).
    { rewrite Hsh. pose proof HB. lia. }
    pose proof (qquot_le_Z 12 1 (11 * sD (N.succ m))%Z
                           (Z.pos (Pos.shiftl 1%positive m)) PD Pq2 Hcross) as T2.
    pose proof (qpow2_neg_div_eq m) as EQ2. hyp_QeqS EQ2 PEQ.
    pose proof (QleS_le _ _ T2) as T2p. rewrite <- PEQ in T2p.
    pose proof (QleS_le _ _ D1m) as D1mp.
    pose proof (proj1 (Qabs_Qle_condition (stoneham_sumN m - stoneham_sumN k)
                        (inject_Z 12 / inject_Z ((11 * sD (N.succ m))%Z)))
                        D1mp) as D1c.
    destruct D1c as [Dc1 Dc2].
    assert (Enegk : (stoneham_sumN k - stoneham_sumN m
                 == - (stoneham_sumN m - stoneham_sumN k))%Q) by ring.
    assert (Hfl1 : (-(inject_Z 12 / inject_Z ((11 * sD (N.succ m))%Z))
                 <= stoneham_sumN k - stoneham_sumN m)%Q).
    { rewrite Enegk. exact (Qopp_le_compat _ _ Dc2). }
    assert (Hfl2 : (stoneham_sumN k - stoneham_sumN m
                 <= inject_Z 12 / inject_Z ((11 * sD (N.succ m))%Z))%Q).
    { rewrite Enegk.
      pose proof (Qopp_le_compat _ _ Dc1) as Hn1.
      rewrite Qopp_involutive in Hn1. exact Hn1. }
    pose proof (proj2 (Qabs_Qle_condition (stoneham_sumN k - stoneham_sumN m)
                        (inject_Z 12 / inject_Z ((11 * sD (N.succ m))%Z)))
                        (conj Hfl1 Hfl2)) as D1mf.
    assert (Hlow : (- qpow2_neg m <= stoneham_sumN k - stoneham_sumN m)%Q).
    { rewrite Enegk.
      apply (Qle_trans _ (-(inject_Z 12 / inject_Z ((11 * sD (N.succ m))%Z)))).
      - exact (Qopp_le_compat _ _ T2p).
      - exact (Qopp_le_compat _ _ Dc2). }
    assert (Hup : (stoneham_sumN k - stoneham_sumN m <= qpow2_neg m)%Q).
    { rewrite Enegk.
      apply (Qle_trans _ (inject_Z 12 / inject_Z ((11 * sD (N.succ m))%Z))).
      - pose proof (Qopp_le_compat _ _ Dc1) as Hn1.
        rewrite Qopp_involutive in Hn1. exact Hn1.
      - exact T2p. }
    pose proof (proj2 (Qabs_Qle_condition (stoneham_sumN k - stoneham_sumN m)
                        (qpow2_neg m)) (conj Hlow Hup)) as PABp.
    pose proof (QleS_le _ _ (qpow2_neg_anti_mono k m Hkm)) as PQmk.
    assert (Pfin : (Qabs (stoneham_sumN k - stoneham_sumN m) <= qpow2_neg k)%Q)
      by exact (Qle_trans _ _ _ PABp PQmk).
    goal_QleS_from Pfin.
Defined.

Definition stoneham_alpha : QReal :=
  mkQReal stoneham_sumN stoneham_alpha_cauchy.

(* ------------------------------------------------------------------------- *)
(* 2. Orbit mechanics: x_{n+1} = (2*x_n + r/s) mod 1 on Q, and the           *)
(*    Stoneham BBP-type shift identity                                       *)
(* ------------------------------------------------------------------------- *)

(* Generic Bailey-Crandall-form step with a rational injection r/s. *)
Definition bc_kick (r s : N -> Q) (n : N) : Q := r n / s n.
Definition bc_step (r s : N -> Q) (x : Q) (n : N) : Q :=
  Qfrac (2 * x + bc_kick r s n).
Definition bc_orbit (x0 : Q) (r s : N -> Q) (n : N) : Q :=
  N.peano_rect (fun _ => Q) x0 (fun k acc => bc_step r s acc k) n.

Lemma bc_orbit_succ : forall (x0 : Q) (r s : N -> Q) (n : N),
  QeqS (bc_orbit x0 r s (N.succ n)) (bc_step r s (bc_orbit x0 r s n) n).
Proof.
  intros x0 r s n.
  assert (P : (bc_orbit x0 r s (N.succ n)
            == bc_step r s (bc_orbit x0 r s n) n)%Q).
  { unfold bc_orbit. rewrite N.peano_rect_succ. cbn beta. reflexivity. }
  goal_QeqS_from P.
Defined.

Lemma bc_orbit_ge0 : forall (x0 : Q) (r s : N -> Q) (n : N),
  QleS 0 x0 -> QleS 0 (bc_orbit x0 r s n).
Proof.
  intros x0 r s n H0. induction n as [| k IH] using N.peano_rect.
  - exact H0.
  - pose proof (bc_orbit_succ x0 r s k) as OS. hyp_QeqS OS POS.
    assert (P : (0 <= bc_orbit x0 r s (N.succ k))%Q).
    { rewrite POS. unfold bc_step.
      hyp_Qle (fst (Qfrac_bounds (2 * bc_orbit x0 r s k + bc_kick r s k))) PQb.
      exact PQb. }
    goal_QleS_from P.
Defined.

Lemma bc_orbit_lt1 : forall (x0 : Q) (r s : N -> Q) (n : N),
  QltS x0 1 -> QltS (bc_orbit x0 r s n) 1.
Proof.
  intros x0 r s n H1. induction n as [| k IH] using N.peano_rect.
  - exact H1.
  - pose proof (bc_orbit_succ x0 r s k) as OS. hyp_QeqS OS POS.
    assert (P : (bc_orbit x0 r s (N.succ k) < 1)%Q).
    { rewrite POS. unfold bc_step.
      hyp_Qlt (snd (Qfrac_bounds (2 * bc_orbit x0 r s k + bc_kick r s k))) PQb.
      exact PQb. }
    goal_QltS_from P.
Defined.

Lemma bc_orbit_ok : forall (x0 : Q) (r s : N -> Q),
  QleS 0 x0 -> QltS x0 1 -> QOrbitOk (bc_orbit x0 r s).
Proof.
  intros x0 r s H0 H1.
  apply (mkQOrbitOk (bc_orbit x0 r s)).
  - intro n. apply (bc_orbit_ge0 x0 r s n H0).
  - intro n. apply (bc_orbit_lt1 x0 r s n H1).
Defined.

(* Fractional-part congruence under Q-equality. *)
Lemma qfrac_compat : forall a b : Q, QeqS a b -> QeqS (Qfrac a) (Qfrac b).
Proof.
  intros a b Hab. hyp_QeqS Hab Pab.
  assert (Pfl : (Qfloor a = Qfloor b)%Z).
  { apply Z.le_antisymm.
    - apply Qfloor_resp_le. rewrite Pab. apply Qle_refl.
    - apply Qfloor_resp_le. rewrite Pab. apply Qle_refl. }
  assert (P : (Qfrac a == Qfrac b)%Q).
  { unfold Qfrac. rewrite Pfl, Pab. ring. }
  goal_QeqS_from P.
Defined.

(* Doubling invariance of the fractional part: {2*{q}} = {2*q}. *)
Lemma qfrac_double : forall q : Q, QeqS (Qfrac (2 * Qfrac q)) (Qfrac (2 * q)).
Proof.
  intro q.
  pose proof (Qfrac_add_int (2 * Qfrac q) (2 * Qfloor q)) as HA.
  assert (H1 : (2 * Qfrac q + inject_Z (2 * Qfloor q) == 2 * q)%Q).
  { unfold Qfrac. rewrite inject_Z_mult. change (inject_Z 2%Z) with 2%Q. ring. }
  apply (QeqS_trans _ (Qfrac (2 * Qfrac q + inject_Z (2 * Qfloor q)))).
  - exact (QeqS_sym _ _ HA).
  - apply qfrac_compat. goal_QeqS_from H1.
Defined.

(* Stoneham instantiation: zero injection, unit denominator. *)
Definition stoneham_r : N -> Q := fun _ => 0.
Definition stoneham_s : N -> Q := fun _ => 1.

Lemma bc_step_stoneham : forall (x : Q) (n : N),
  QeqS (bc_step stoneham_r stoneham_s x n) (Qfrac (2 * x)).
Proof.
  intros x n.
  assert (H : (2 * x + bc_kick stoneham_r stoneham_s n == 2 * x)%Q)
    by (unfold bc_kick, stoneham_r, stoneham_s; cbn beta; unfold Qdiv; ring).
  apply qfrac_compat. goal_QeqS_from H.
Defined.

(* The Stoneham truncation orbit: doubling orbit seeded by {s(K)}. *)
Definition stoneham_trunc_orbit (K : nat) : N -> Q :=
  bc_orbit (Qfrac (StonehamS K)) stoneham_r stoneham_s.

Lemma stoneham_trunc_orbit_ok : forall K : nat, QOrbitOk (stoneham_trunc_orbit K).
Proof.
  intro K. unfold stoneham_trunc_orbit.
  apply (bc_orbit_ok (Qfrac (StonehamS K)) stoneham_r stoneham_s).
  - exact (fst (Qfrac_bounds (StonehamS K))).
  - exact (snd (Qfrac_bounds (StonehamS K))).
Defined.

(* BBP-type shift identity (Stoneham version): iterating the doubling map
   on the seed {s(K)} multiplies the series carrier by 2^|n| mod 1. *)
Lemma stoneham_trunc_orbit_shift : forall (K : nat) (n : N),
  QeqS (stoneham_trunc_orbit K n) (Qfrac (Qpow_N 2 n * StonehamS K)).
Proof.
  intros K n. unfold stoneham_trunc_orbit.
  induction n as [| k IH] using N.peano_rect.
  - apply (QeqS_trans _ (Qfrac (StonehamS K))).
    + change (bc_orbit (Qfrac (StonehamS K)) stoneham_r stoneham_s 0%N)
        with (Qfrac (StonehamS K)). apply QeqS_refl.
    + apply qfrac_compat. change (Qpow_N 2 0%N) with 1%Q.
      assert (HPb : (StonehamS K == 1%Q * StonehamS K)%Q) by ring.
      goal_QeqS_from HPb.
  - pose proof (bc_orbit_succ (Qfrac (StonehamS K)) stoneham_r stoneham_s k) as OS.
    pose proof (bc_step_stoneham (bc_orbit (Qfrac (StonehamS K)) stoneham_r stoneham_s k)
                                 k) as BSS.
    hyp_QeqS IH PIH.
    pose proof (Qpow_N_succ 2 k) as EPNS. hyp_QeqS EPNS EPN.
    pose proof (qfrac_double (Qpow_N 2 k * StonehamS K)) as ED.
    pose proof (QeqS_trans _ _ _ OS BSS) as H1.
    assert (H2 : QeqS (Qfrac (2 * bc_orbit (Qfrac (StonehamS K)) stoneham_r stoneham_s k))
                       (Qfrac (2 * Qfrac (Qpow_N 2 k * StonehamS K)))).
    { apply qfrac_compat.
      assert (P2m : (2 * bc_orbit (Qfrac (StonehamS K)) stoneham_r stoneham_s k
                 == 2 * Qfrac (Qpow_N 2 k * StonehamS K))%Q)
        by (rewrite PIH; ring).
      goal_QeqS_from P2m. }
    pose proof (QeqS_trans _ _ _ H1 H2) as H3.
    pose proof (QeqS_trans _ _ _ H3 ED) as H5.
    assert (H6 : QeqS (Qfrac (2 * (Qpow_N 2 k * StonehamS K)))
                       (Qfrac (Qpow_N 2 (N.succ k) * StonehamS K))).
    { apply qfrac_compat.
      assert (HP : (2 * (Qpow_N 2 k * StonehamS K)
                 == Qpow_N 2 (N.succ k) * StonehamS K)%Q).
      { rewrite EPN. ring. }
      goal_QeqS_from HP. }
    exact (QeqS_trans _ _ _ H5 H6).
Defined.

(* ------------------------------------------------------------------------- *)
(* 3. Statement face: IsNormalWithModulus, the equidistribution bridge,      *)
(*    and the open-goal registration                                         *)
(* ------------------------------------------------------------------------- *)

(* Cylinder counter: n < N0 with lo <= u(n) < hi, in C0 counting style. *)
Definition cyl_count (u : N -> Q) (N0 : N) (lo hi : Q) : N :=
  N.peano_rect (fun _ => N) 0%N
    (fun k acc => if andb (Qle_bool lo (u k)) (negb (Qle_bool hi (u k)))
                  then N.succ acc else acc) N0.

Lemma cyl_count_succ : forall (u : N -> Q) (k : N) (lo hi : Q),
  NeqS (cyl_count u (N.succ k) lo hi)
       ((cyl_count u k lo hi
         + (if andb (Qle_bool lo (u k)) (negb (Qle_bool hi (u k)))
            then 1%N else 0%N))%N).
Proof.
  intros u k lo hi. unfold cyl_count. rewrite N.peano_rect_succ. cbn beta.
  set (R := N.peano_rect (fun _ => N) 0%N
              (fun k acc => if andb (Qle_bool lo (u k)) (negb (Qle_bool hi (u k)))
               then N.succ acc else acc) k).
  assert (P : (if andb (Qle_bool lo (u k)) (negb (Qle_bool hi (u k)))
               then N.succ R else R)
             = (R + (if andb (Qle_bool lo (u k)) (negb (Qle_bool hi (u k)))
                     then 1%N else 0%N))%N).
  { destruct (andb (Qle_bool lo (u k)) (negb (Qle_bool hi (u k))));
      [cbn; lia | cbn; lia]. }
  goal_NeqS_from P.
Defined.

Lemma cyl_count_add : forall (u : N -> Q) (N0 : N) (lo hi : Q),
  QleS lo hi ->
  NeqS ((cyl_count u N0 lo hi + count_lt u N0 lo)%N) (count_lt u N0 hi).
Proof.
  intros u N0 lo hi Hlohi. hyp_Qle Hlohi Plohi.
  induction N0 as [| k IH] using N.peano_rect.
  - assert (Pz : ((cyl_count u 0%N lo hi + count_lt u 0%N lo)%N
                 = count_lt u 0%N hi)%N) by reflexivity.
    goal_NeqS_from Pz.
  - pose proof (count_lt_succ u k lo) as SL. hyp_NeqS SL EL.
    pose proof (count_lt_succ u k hi) as SH. hyp_NeqS SH EH.
    pose proof (cyl_count_succ u k lo hi) as SC. hyp_NeqS SC EC.
    hyp_NeqS IH Ei.
    assert (P : ((cyl_count u (N.succ k) lo hi + count_lt u (N.succ k) lo)%N
                 = count_lt u (N.succ k) hi)%N).
    { rewrite EC, EL, EH.
      destruct (Qle_bool hi (u k)) eqn:B1.
      + assert (B2t : Qle_bool lo (u k) = true).
        { assert (PHk : (hi <= u k)%Q) by (apply Qle_bool_iff; exact B1).
          apply Qle_bool_iff. exact (Qle_trans lo hi (u k) Plohi PHk). }
        rewrite B2t. cbn. lia.
      + destruct (Qle_bool lo (u k)) eqn:B2.
        * cbn. lia.
        * cbn. lia. }
    goal_NeqS_from P.
Defined.

(* Local minimal normality-with-modulus statement face for an exact Q orbit:
   cylinder frequencies of length-L base-b blocks with explicit modulus. *)
Record IsNormalWithModulus (b : N) (u : N -> Q) : Set := mkIsNormalWithModulus {
  inm_orbit_ge0 : forall n : N, QleS 0 (u n);
  inm_orbit_lt1 : forall n : N, QltS (u n) 1;
  inm_mod : N -> Q -> N;
  inm_mod_pos : forall (L : N) (eps : Q), QltS 0 eps -> NleS 1%N (inm_mod L eps);
  inm_freq : forall (L : N) (eps : Q), QltS 0 eps ->
    forall (N0 : N), NleS (inm_mod L eps) N0 -> forall (w : N), NltS w (N.pow b L) ->
      QleS (Qabs (inject_Z (Z.of_N (cyl_count u N0
              (inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L)
              (inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L)))
             / inject_Z (Z.of_N N0)
             - (1 # 1) / Qpow_N (inject_Z (Z.of_N b)) L)) eps
}.

(* KEY BRIDGE (proven this round): orbit equidistribution with explicit
   modulus implies base-b normality with explicit modulus.  This is the
   Bailey-Crandall directional reduction; the deep open part is the
   equidistribution of the Stoneham carrier itself, registered below. *)
Lemma isnormal_of_equidist : forall (b : N) (u : N -> Q),
  NleS 1%N b -> QOrbitOk u -> EquidistModulus u -> IsNormalWithModulus b u.
Proof.
  intros b u Hb Hou Hem.
  refine (mkIsNormalWithModulus b u (qo_ge0 u Hou) (qo_lt1 u Hou)
            (fun L eps => em_mod u Hem (eps / 2)) _ _).
  - intros L eps Heps.
    hyp_Qlt Heps Peps.
    assert (Heps2 : QltS 0 (eps / 2)).
    { exact (qlt_half_pos eps Peps). }
    cbn beta. exact (em_mod_pos u Hem (eps / 2) Heps2).
  - intros L eps Heps N0 HN0 w Hwlt. cbn beta.
    hyp_Qlt Heps Peps.
    assert (Heps2 : QltS 0 (eps / 2)).
    { exact (qlt_half_pos eps Peps). }
    pose proof (Qpow_N_inject_Z (Z.of_N b) L) as HBz. hyp_QeqS HBz PxBz.
    hyp_Nle Hb Pb1.
    assert (Pb1z : (1 <= Z.of_N b)%Z).
    { assert (P0 : (Z.of_N 1%N <= Z.of_N b)%Z)
        by (apply (proj1 (N2Z.inj_le 1%N b)); exact Pb1).
      change (Z.of_N 1%N) with 1%Z in P0. exact P0. }
    assert (HB : (0 < (Z.of_N b) ^ (Z.of_N L))%Z).
    { apply Z.pow_pos_nonneg.
      - pose proof Pb1z. lia.
      - apply (proj1 (N2Z.inj_le 0%N L)). apply N.le_0_l. }
    assert (PBi : (0 < inject_Z ((Z.of_N b) ^ (Z.of_N L))%Z)%Q)
      by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
    assert (HBq : (0 < Qpow_N (inject_Z (Z.of_N b)) L)%Q)
      by (rewrite PxBz; exact PBi).
    assert (HBnz : ~ Qpow_N (inject_Z (Z.of_N b)) L == 0)
      by (apply Qnot_eq_sym; apply Qlt_not_eq; exact HBq).
    hyp_Nlt Hwlt Pwlt.
    assert (Pwz : (Z.of_N w < Z.of_N (N.pow b L))%Z)
      by (apply (proj1 (N2Z.inj_lt w (N.pow b L))); exact Pwlt).
    rewrite N2Z.inj_pow in Pwz.
    pose proof (N2Z.inj_succ w) as PWS.
    (* thresholds *)
    assert (Hlo0 : QleS 0 (inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L)).
    { assert (P : (0 <= inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L)%Q).
      { apply (Qmult_lt_0_le_reg_r 0 (inject_Z (Z.of_N w)
                 / Qpow_N (inject_Z (Z.of_N b)) L) (Qpow_N (inject_Z (Z.of_N b)) L) HBq).
        rewrite Qmult_0_l.
        rewrite (qdiv_mul_r (inject_Z (Z.of_N w)) (Qpow_N (inject_Z (Z.of_N b)) L) HBnz).
        unfold Qle, inject_Z. cbn [Qnum Qden].
        pose proof (N2Z.is_nonneg w). lia. }
      goal_QleS_from P. }
    assert (Hhi1 : QleS (inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L) 1).
    { assert (P : (inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L <= 1)%Q).
      { apply (Qmult_lt_0_le_reg_r (inject_Z (Z.of_N (N.succ w))
                 / Qpow_N (inject_Z (Z.of_N b)) L) 1 (Qpow_N (inject_Z (Z.of_N b)) L) HBq).
        rewrite (qdiv_mul_r (inject_Z (Z.of_N (N.succ w)))
                   (Qpow_N (inject_Z (Z.of_N b)) L) HBnz).
        rewrite Qmult_1_l. rewrite PxBz.
        unfold Qle, inject_Z. cbn [Qnum Qden]. rewrite PWS. lia. }
      goal_QleS_from P. }
    assert (Hlohi : QleS (inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L)
                         (inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L)).
    { assert (P : (inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L
                <= inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L)%Q).
      { apply (Qmult_lt_0_le_reg_r (inject_Z (Z.of_N w)
                 / Qpow_N (inject_Z (Z.of_N b)) L)
                 (inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L)
                 (Qpow_N (inject_Z (Z.of_N b)) L) HBq).
        rewrite (qdiv_mul_r (inject_Z (Z.of_N w)) (Qpow_N (inject_Z (Z.of_N b)) L) HBnz).
        rewrite (qdiv_mul_r (inject_Z (Z.of_N (N.succ w)))
                   (Qpow_N (inject_Z (Z.of_N b)) L) HBnz).
        unfold Qle, inject_Z. cbn [Qnum Qden]. rewrite PWS. lia. }
      goal_QleS_from P. }
    pose proof (QleS_trans _ _ _ Hlohi Hhi1) as Hlo1.
    pose proof (QleS_trans _ _ _ Hlo0 Hlohi) as Hhi0.
    (* discrepancy premises on both thresholds *)
    pose proof (em_disc u Hem (eps / 2) Heps2 N0 HN0
                  (inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L)
                  Hlo0 Hlo1) as Dlo.
    pose proof (em_disc u Hem (eps / 2) Heps2 N0 HN0
                  (inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L)
                  Hhi0 Hhi1) as Dhi.
    hyp_Qle Dlo PDlo. hyp_Qle Dhi PDhi.
    (* additivity and the frequency identity *)
    pose proof (cyl_count_add u N0
                  (inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L)
                  (inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L)
                  Hlohi) as HADD. hyp_NeqS HADD PADD.
    pose proof (injZ_add (cyl_count u N0
              (inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L)
              (inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L))
              (count_lt u N0 (inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L))) as HIA.
    rewrite PADD in HIA. hyp_QeqS HIA PHIA'.
    assert (Hdiv : (inject_Z (Z.of_N (cyl_count u N0
                (inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L)
                (inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L)))
                / inject_Z (Z.of_N N0)
             == inject_Z (Z.of_N (count_lt u N0 (inject_Z (Z.of_N (N.succ w))
                        / Qpow_N (inject_Z (Z.of_N b)) L))) / inject_Z (Z.of_N N0)
             - inject_Z (Z.of_N (count_lt u N0 (inject_Z (Z.of_N w)
                        / Qpow_N (inject_Z (Z.of_N b)) L))) / inject_Z (Z.of_N N0))%Q).
    { pose proof (Qdiv_add_distr_S (inject_Z (Z.of_N (cyl_count u N0
              (inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L)
              (inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L))))
              (inject_Z (Z.of_N (count_lt u N0 (inject_Z (Z.of_N w)
                        / Qpow_N (inject_Z (Z.of_N b)) L))))
              (inject_Z (Z.of_N N0))) as HDA. hyp_QeqS HDA PHDA.
      assert (HDA2 : ((inject_Z (Z.of_N (cyl_count u N0
                    (inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L)
                    (inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L)))
                    + inject_Z (Z.of_N (count_lt u N0 (inject_Z (Z.of_N w)
                              / Qpow_N (inject_Z (Z.of_N b)) L))))
                    / inject_Z (Z.of_N N0)
                  == inject_Z (Z.of_N (count_lt u N0 (inject_Z (Z.of_N (N.succ w))
                            / Qpow_N (inject_Z (Z.of_N b)) L))) / inject_Z (Z.of_N N0))%Q)
        by (rewrite PHIA'; ring).
      rewrite <- HDA2, PHDA. ring. }
    (* target-frequency identity: 1/b^L = hi - lo *)
    pose proof (injZ_succN w) as HS. hyp_QeqS HS PHS.
    assert (PfbQ : (inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L
                 - inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L
                 == (1 # 1) / Qpow_N (inject_Z (Z.of_N b)) L)%Q).
    { rewrite PHS. unfold Qdiv. ring. }
    assert (Pfb : QeqS ((1 # 1) / Qpow_N (inject_Z (Z.of_N b)) L)
                        (inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L
                       - inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L)).
    { apply QeqS_sym. goal_QeqS_from PfbQ. }
    hyp_QeqS Pfb PFB.
    (* triangle: eps halves compose into eps (constant division is opaque
       to the linear solver, so bridge explicitly), then the two discrepancy
       bounds give both sides of the absolute-value estimate linearly. *)
    assert (HE2 : (eps == eps / 2 + eps / 2)%Q).
    { destruct eps as [n d]. unfold Qdiv, Qeq, Qplus.
      cbn [Qnum Qden Qinv Qmult Pos.mul].
      repeat rewrite Pos2Z.inj_mul.
      replace (Z.pos (2%positive)) with 2%Z by reflexivity.
      ring. }
    pose proof (qabs_sub_split_eq
                  (inject_Z (Z.of_N (count_lt u N0 (inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L))) / inject_Z (Z.of_N N0))
                  (inject_Z (Z.of_N (count_lt u N0 (inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L))) / inject_Z (Z.of_N N0))
                  (inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L)
                  (inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L)
                  (eps / 2)
                  (inject_Z (Z.of_N (cyl_count u N0 (inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L) (inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L))) / inject_Z (Z.of_N N0))
                  ((1 # 1) / Qpow_N (inject_Z (Z.of_N b)) L)
                  Hdiv PFB PDhi PDlo) as [Hlow Hup].
    pose proof (proj2 (Qabs_Qle_condition (inject_Z (Z.of_N (cyl_count u N0 (inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L) (inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L))) / inject_Z (Z.of_N N0) - ((1 # 1) / Qpow_N (inject_Z (Z.of_N b)) L)) (eps / 2 + eps / 2)) (conj Hup Hlow)) as PT2.
    assert (Pfin : (Qabs (inject_Z (Z.of_N (cyl_count u N0 (inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L) (inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L))) / inject_Z (Z.of_N N0) - ((1 # 1) / Qpow_N (inject_Z (Z.of_N b)) L)) <= eps)%Q).
    { apply (Qle_trans _ (eps / 2 + eps / 2)).
      - exact PT2.
      - unfold Qle, Qeq in HE2. unfold Qle. lia. }
    goal_QleS_from Pfin.
Defined.

(* ------------------------------------------------------------------------- *)
(* 4. Open-goal registration face                                            *)
(* ------------------------------------------------------------------------- *)

(* Carrier predicate pinning u to the Stoneham doubling orbit: for every
   shift n and every truncation depth K the torus distance from u(n) to the
   shifted partial sum {2^n * s(K)} is at most 2^n * (12/11) * t_{K+1}.
   Any true orbit of alpha_{2,3} satisfies this by the part-1 tail bound;
   any u satisfying it coincides with the alpha orbit in the limit. *)
Definition stoneham_shift_ok (u : N -> Q) : Set :=
  forall (n : N) (K : nat),
    QleS (Qdist_torus (u n) (Qfrac (Qpow_N 2 n * StonehamS K)))
         (inject_Z (Z.of_N (N.pow 2 n)) * inject_Z 12
          / inject_Z ((11 * sD (N.succ (N.of_nat K)))%Z)).

(* OPEN GOAL (Bailey-Borwein-Crandall analytic core, honestly registered).
   Inhabit this type with a carrier u that (i) lives in [0,1), (ii) is
   equidistributed with explicit modulus on Q, and (iii) satisfies the
   Stoneham shift estimate.  This is the deep theorem that alpha_{2,3} is
   normal in base 2.  It is left UNINHABITED in this leaf; no closure is
   claimed.  Via stoneham_23_goal_normal below, any inhabitant gives the
   IsNormalWithModulus record. *)
Inductive stoneham_23_normal_base2 : Set :=
| mkStoneham23Goal :
    forall u : N -> Q,
      prod (QOrbitOk u)
           (prod (EquidistModulus u) (stoneham_shift_ok u)) ->
      stoneham_23_normal_base2.

Definition stoneham23_carrier (g : stoneham_23_normal_base2) : N -> Q :=
  match g with mkStoneham23Goal u _ => u end.

(* Statement face plus key bridge composed: any inhabitant of the open goal
   yields base-2 normality with explicit modulus. *)
Lemma stoneham_23_goal_normal : forall g : stoneham_23_normal_base2,
  IsNormalWithModulus 2%N (stoneham23_carrier g).
Proof.
  intros g. destruct g as [u [Hok [Heq Hsh]]].
  pose proof (NleS_refl 2%N) as H2.
  exact (isnormal_of_equidist 2%N u H2 Hok Heq).
Defined.

(* Proven statement face at base 2 (the first key bridge, instantiated). *)
Corollary stoneham_23_normal_via_equidist : forall u : N -> Q,
  QOrbitOk u -> EquidistModulus u -> IsNormalWithModulus 2%N u.
Proof.
  intros u Hok Heq.
  pose proof (NleS_refl 2%N) as H2.
  exact (isnormal_of_equidist 2%N u H2 Hok Heq).
Defined.

Print Assumptions stoneham_tailfrom_bound.
Print Assumptions stoneham_sum_cauchyN.
Print Assumptions stoneham_sum_cauchy.
Print Assumptions stoneham_alpha_cauchy.
Print Assumptions stoneham_trunc_orbit_shift.
Print Assumptions isnormal_of_equidist.
Print Assumptions stoneham_23_goal_normal.
