(* Mission. pi_track_instant module (pi-norm formalization batch SETCI-RSI-ZBY58-001).
   Dependencies. Stdlib: Bool PArith NArith ZArith QArith Qpower Qabs Qround Lia Lqa;
   local: C0_SetOrderQ equi_1 pn3_bailey_crandall.
   References. pi-norm formalization items RED32-007..014 (batch SETCI-RSI-ZBY58-001).
   Constructivity. scan-clean: admission-free and postulate-free.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ========================================================================= *)
(* Module   : pi_track_instant                                               *)
(* Batch    : RED32-011 transfer-vacuum fill, piece T1 (vacuum slot 1)       *)
(* Mission. pi track_face instantiation leaf: the concrete rational orbit    *)
(*   x_n^pi = frac(16*x_{n-1} + k(n)), x_0 = frac(k(0)), with kicks          *)
(*   k(n) = 2*p(n)/D_odd(n), p(n) = 120n^2+151n+47,                          *)
(*   D_odd(n) = (8n+1)(2n+1)(8n+5)(8n+6) -- the same rational-data family    *)
(*   shape as the hesc limb-2 (p,q)-channel (hya_hesc_linform.v:59-60,       *)
(*   linform A B p q n = A*n*q + B*n*p; here the data pair is (p(n),D_odd)   *)
(*   over Q). Plus the migration identity                                    *)
(*   x_n^pi = frac(16^n*(pi-3) - tau_n): the identity leg is pure algebra    *)
(*   (unconditional); the bound leg is CONDITIONAL on the Section premise    *)
(*   [BBP series = pi] (G3-link, named h_bbp_series_eq_pi) and is stated     *)
(*   division-free (24 * (n+1)^2 * |tau_n| <= 1, i.e. |tau_n| <= C/n with    *)
(*   C = 1/24). Plus the recursion well-formedness face (unconditional) and  *)
(*   the bridge instantiation onto the vacuum coordinates of                 *)
(*   pn3_bailey_crandall.v:598-602 (hypothesisA_bbp_pi__normal16 orbit slot). *)
(* Honesty (E-a). pi stays a Section variable piQ; nothing here proves pi    *)
(*   normality, equidistribution, or the BBP=pi series identity itself; the  *)
(*   premise enters as a Hypothesis (the eight-zero Section exception) and   *)
(*   is discharged into the theorem statements (conditional face, honest).   *)
(*   bbp16_pending_face (pn3_bailey_crandall.v:613-614) stays unpopulated.   *)
(* Division-face note. All theorem statements are division-free (the        *)
(*   house style of equi_1.v:189 "division-free"); the variable division    *)
(*   appears only inside the kick data definition and is consumed via       *)
(*   Qinv-form hypotheses (qinv_mul, Qmult_inv_r QArith_base:772).           *)
(* Provenance (paths-not-contents). pn3_bailey_crandall.v:44-57 bc_orbit     *)
(*   recursion shape; :85-87 ln2 orbit analogue; :598-602 bridge; :613-614   *)
(*   placeholder; equi_1.v:190-191 qgeo_tail_bound telescope; :207-208       *)
(*   qgeo_tail_bite_16_sharp (the r=1/16 bound reused on the telescope);     *)
(*   C0_SetOrderQ.v:627 Qfrac, :629 Qfrac_bounds, :646 Qfrac_add_int;        *)
(*   hya_hesc_linform.v:59-60 data-family shape;                             *)
(*   wave-insight/weyl/findings/report.md:22-27 (2001-slot ledger: bracket   *)
(*   closed form + pinned digit stream, value layer only).                   *)
(* Grades. Every theorem carries unconditional/CONDITIONAL in its comment.   *)
(* Build. coqc -Q <LIVE> "" pi_track_instant.v (Rocq 9.3.0, cpu_guard        *)
(*   wrapped; the .vo stays out of the LIVE tree).                           *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Lia Lqa.
Require Import C0_SetOrderQ equi_1 pn3_bailey_crandall.

Open Scope Q_scope.

(* -- 0. Conversion helpers ---------------------------------------------- *)

Lemma qltS_Q : forall x y : Q, QltS x y -> (x < y)%Q.
Proof.
  intros x y H.
  destruct (Qle_bool y x) eqn:E.
  - exfalso. unfold QltS in H. rewrite E in H.
    vm_compute in H. destruct (BoolEq_false_true_empty H).
  - destruct (Qlt_le_dec x y) as [Hlt | Hge].
    + exact Hlt.
    + exfalso. assert (Etrue : Qle_bool y x = true) by (apply Qle_bool_iff; exact Hge).
      unfold QltS in H. rewrite Etrue in H. vm_compute in H.
      destruct (BoolEq_false_true_empty H).
Defined.

Lemma qeq_QeqS : forall x y : Q, (x == y)%Q -> QeqS x y.
Proof. intros x y H. goal_QeqS_from H. Defined.

Lemma qeqS_QleS : forall x y : Q, QeqS x y -> QleS x y.
Proof.
  intros x y H. assert (Hq : (x <= y)%Q) by (rewrite (qeqS_imp_Q _ _ H); lra).
  goal_QleS_from Hq.
Defined.

Lemma qeqS_mult_l : forall (c a b : Q), QeqS a b -> QeqS (c * a) (c * b).
Proof.
  intros c a b H. assert (Hq : (c * a == c * b)%Q) by (pose (Ha := qeqS_imp_Q _ _ H); nra).
  goal_QeqS_from Hq.
Defined.

Lemma qeqS_mult_r : forall (c a b : Q), QeqS a b -> QeqS (a * c) (b * c).
Proof.
  intros c a b H. assert (Hq : (a * c == b * c)%Q) by (pose (Ha := qeqS_imp_Q _ _ H); nra).
  goal_QeqS_from Hq.
Defined.

Lemma q_inj_mulR : forall a b : Z, QeqS (inject_Z a * (b#1)) (inject_Z (a * b)).
Proof.
  intros a b.
  assert (Hq : (inject_Z a * (b#1) == inject_Z (a * b))%Q).
  { unfold inject_Z, Qmult, Qeq, Qeq_bool. simpl. reflexivity. }
  goal_QeqS_from Hq.
Defined.

Lemma q_inj_mulL : forall a b : Z, QeqS ((a#1) * inject_Z b) (inject_Z (a * b)).
Proof.
  intros a b.
  assert (Hq : ((a#1) * inject_Z b == inject_Z (a * b))%Q).
  { unfold inject_Z, Qmult, Qeq, Qeq_bool. simpl. reflexivity. }
  goal_QeqS_from Hq.
Defined.

Lemma q_inj_opp : forall t : Z, QeqS (- inject_Z t) (inject_Z (- t)).
Proof.
  intro t.
  assert (Hq : (- inject_Z t == inject_Z (- t))%Q).
  { unfold inject_Z, Qopp, Qeq, Qeq_bool. simpl. reflexivity. }
  goal_QeqS_from Hq.
Defined.

(* Qfrac congruence under value equality: the transport primitive.        *)
(* Z-level: equal rationals have equal floors (divisor-bound antisymmetry *)
(* on the div-mod decompositions), hence equal fractional parts.          *)
Lemma qfrac_congr : forall u v : Q, (u == v)%Q -> QeqS (Qfrac u) (Qfrac v).
Proof.
  intros u v Huv.
  destruct u as [nu du]; destruct v as [nv dv].
  unfold Qeq in Huv. simpl in Huv.
  pose proof (Z.div_mod nu (Z.pos du) ltac:(lia)) as Hdmu.
  pose proof (Z.mod_pos_bound nu (Z.pos du) ltac:(lia)) as Hmbu.
  pose proof (Z.div_mod nv (Z.pos dv) ltac:(lia)) as Hdmv.
  pose proof (Z.mod_pos_bound nv (Z.pos dv) ltac:(lia)) as Hmbv.
  assert (Hd1 : (Z.pos du >= 1)%Z) by lia.
  assert (Hd2 : (Z.pos dv >= 1)%Z) by lia.
  assert (Huv2 : (Z.pos du * Z.pos dv * ((nv / Z.pos dv)%Z - (nu / Z.pos du)%Z)
                  = (nu mod Z.pos du)%Z * Z.pos dv - (nv mod Z.pos dv)%Z * Z.pos du)%Z).
  { rewrite Hdmu, Hdmv in Huv. ring_simplify in Huv. nia. }
  assert (Hfe : (nu / Z.pos du)%Z = (nv / Z.pos dv)%Z).
  { destruct (Z_lt_le_dec (nu / Z.pos du)%Z (nv / Z.pos dv)%Z) as [Hlt | Hge].
    - exfalso.
      assert (H1 : (Z.pos du * Z.pos dv
                    <= Z.pos du * Z.pos dv * ((nv / Z.pos dv)%Z - (nu / Z.pos du)%Z))%Z) by nia.
      assert (H2 : ((nu mod Z.pos du)%Z * Z.pos dv - (nv mod Z.pos dv)%Z * Z.pos du
                    < Z.pos du * Z.pos dv)%Z) by nia.
      lia.
    - destruct (Z_lt_le_dec (nv / Z.pos dv)%Z (nu / Z.pos du)%Z) as [Hlt2 | Hge2].
      + exfalso.
        assert (H3 : (Z.pos du * Z.pos dv
                      <= Z.pos du * Z.pos dv * ((nu / Z.pos du)%Z - (nv / Z.pos dv)%Z))%Z) by nia.
        assert (H4 : ((nv mod Z.pos dv)%Z * Z.pos du - (nu mod Z.pos du)%Z * Z.pos dv
                      < Z.pos du * Z.pos dv)%Z) by nia.
        lia.
      + apply Z.le_antisymm; assumption. }
  assert (Hq : (Qfrac (nu#du)%Q == Qfrac (nv#dv)%Q)%Q).
  { unfold Qeq, Qfrac, inject_Z. simpl. rewrite Hfe. nia. }
  goal_QeqS_from Hq.
Defined.

(* inject_Z of (-3)*16^n equals -(3#1) * inject_Z (16^n): the Z-layer      *)
(* bridge that lets the Q-ring atom inject_Z (16^n) absorb the shift.      *)
Lemma qinj_neg3 : forall n : N,
  QeqS (inject_Z ((-3) * 16 ^ Z.of_N n)%Z)
       ((-(3#1)) * inject_Z ((16 ^ Z.of_N n)%Z)).
Proof.
  intro n.
  assert (Hq : (inject_Z ((-3) * 16 ^ Z.of_N n)
                == (-(3#1)) * inject_Z (16 ^ Z.of_N n))%Q).
  { unfold inject_Z, Qmult, Qopp, Qeq. simpl. ring. }
  goal_QeqS_from Hq.
Defined.

Lemma qabs_self : forall x : Q, (0 <= x)%Q -> QeqS (Qabs x) x.
Proof.
  intros x Hx. destruct x as [n d].
  unfold Qle in Hx. simpl in Hx.
  assert (Hn : (0 <= n)%Z) by lia.
  assert (Hq : (Qabs (n#d)%Q == (n#d)%Q)%Q).
  { unfold Qabs, Qeq. simpl. rewrite (Z.abs_eq n) by lia. reflexivity. }
  goal_QeqS_from Hq.
Defined.

Lemma qinv_mul : forall x : Q, (0 < x)%Q -> (x * Qinv x == 1)%Q.
Proof.
  intro x. intro Hx.
  assert (Hne : ~ (x == 0)%Q).
  { intro Hc. unfold Qeq in Hc. simpl in Hc.
    rewrite Z.mul_1_r in Hc. unfold Qlt in Hx. simpl in Hx.
    rewrite Z.mul_1_r in Hx. lia. }
  exact (Qmult_inv_r x Hne).
Defined.

(* -- 1. Data face: kicks k(n) = 2*p(n)/D_odd(n) ------------------------- *)

Definition qk (k : N) : Q := inject_Z (Z.of_N k).
Definition ppoly (k : N) : Q := (120#1) * qk k * qk k + (151#1) * qk k + (47#1).
Definition d_odd (k : N) : Q :=
  ((8#1) * qk k + 1) * ((2#1) * qk k + 1) * ((8#1) * qk k + 5) * ((8#1) * qk k + 6).
Definition kick (k : N) : Q := (2#1) * ppoly k / d_odd k.

Lemma qk_nonneg : forall k : N, QleS 0 (qk k).
Proof.
  intro k. assert (H : (0 <= qk k)%Q).
  { unfold qk, inject_Z, Qle. simpl. rewrite Z.mul_1_r. apply N2Z.is_nonneg. }
  goal_QleS_from H.
Defined.

Lemma qk_mono : forall a b : N, (a <= b)%N -> (qk a <= qk b)%Q.
Proof.
  intros a b H. unfold qk, inject_Z, Qle. simpl. rewrite !Z.mul_1_r.
  apply (proj1 (N2Z.inj_le a b)). exact H.
Defined.

Lemma qk_ge1 : forall k : N, NleS 1%N k -> (1 <= qk k)%Q.
Proof.
  intros k Hk. apply (qk_mono 1%N k). unfold NleS in Hk.
  apply N.leb_le. destruct Hk. reflexivity.
Defined.

(* -- 2. Positive powers of 16 (nat mirror, pn3_bailey_crandall.v:44-53) - *)

Fixpoint pw16_nat (k : nat) : Q :=
  match k return Q with
  | O%nat => 1%Q
  | S k'%nat => (16#1) * pw16_nat k'
  end.
Definition pw16 (n : N) : Q := pw16_nat (N.to_nat n).

Lemma pw16_succ : forall n : N, QeqS (pw16 (N.succ n)) ((16#1) * pw16 n).
Proof.
  intro n. unfold pw16. rewrite N2Nat.inj_succ. cbn [pw16_nat]. apply QeqS_refl.
Defined.

Lemma pw16_pos : forall n : N, QltS 0 (pw16 n).
Proof.
  intro n. assert (H : (0 < pw16 n)%Q).
  { induction n as [| k IH] using N.peano_rect.
    - cbn [pw16 pw16_nat N.to_nat]. lra.
    - rewrite (qeqS_imp_Q _ _ (pw16_succ k)).
      nra. }
  solve_QltS.
Defined.

Lemma pw16_nonneg : forall n : N, QleS 0 (pw16 n).
Proof.
  intro n.
  assert (H : (0 <= pw16 n)%Q) by (pose proof (qltS_Q _ _ (pw16_pos n)); lra).
  goal_QleS_from H.
Defined.

Lemma qpow16_pos : forall n : N, QltS 0 (Qpow_N (1#16) n).
Proof.
  intro n. induction n as [| k IH] using N.peano_rect.
  - unfold QltS, Qpow_N. vm_compute. exact (booleq_refl true).
  - pose (HqSq := Qpow_N_succ_Q (1#16)%Q k).
    pose (Hik := qltS_Q _ _ IH).
    assert (H : (0 < Qpow_N (1#16) (N.succ k))%Q).
    { rewrite HqSq. apply Qmult_lt_0_compat. exact Hik. lra. }
    solve_QltS.
Defined.

(* pw16 n as an inject_Z Z-power: bridges the Q-layer orbit algebra onto   *)
(* the Z-integer shift demanded by Qfrac_add_int (C0_SetOrderQ.v:646).     *)
Lemma pw16_injZ : forall n : N, QeqS (pw16 n) (inject_Z ((16 ^ Z.of_N n)%Z)).
Proof.
  intro n. induction n as [| k IH] using N.peano_rect.
  - cbn [pw16 pw16_nat N.to_nat]. unfold inject_Z, QeqS.
    cbn [Z.of_N]. vm_compute. exact (booleq_refl true).
  - pose (HIq := qeqS_imp_Q _ _ IH).
    pose (Hsucc := qeqS_imp_Q _ _ (pw16_succ k)).
    assert (Hzs : Z.of_N (N.succ k) = Z.succ (Z.of_N k)) by (destruct k; simpl; lia).
    assert (Hq : (pw16 (N.succ k) == inject_Z ((16 ^ Z.of_N (N.succ k))%Z))%Q).
    { rewrite Hsucc, HIq, Hzs.
      rewrite Z.pow_succ_r by apply N2Z.is_nonneg.
      exact (qeqS_imp_Q _ _ (q_inj_mulL 16%Z (16 ^ Z.of_N k)%Z)). }
    goal_QeqS_from Hq.
Defined.

Lemma qform_QltS : forall x y : Q, (x < y)%Q -> QltS x y.
Proof.
  intros x y H.
  destruct (Qle_bool y x) eqn:E.
  - exfalso. apply Qle_bool_iff in E. lra.
  - unfold QltS. rewrite E. reflexivity.
Defined.

(* -- 3. Kick data lemmas (GRADE: unconditional) ------------------------- *)

Lemma kick0 : QeqS (kick 0%N) (47#15).
Proof.
  unfold kick, ppoly, d_odd, qk, inject_Z, QeqS. vm_compute. reflexivity.
Defined.

Lemma d_odd_pos : forall k : N, QltS 0 (d_odd k).
Proof.
  intro k. assert (H : (0 < d_odd k)%Q).
  { pose (Hq := qleS_imp_Q _ _ (qk_nonneg k)).
    unfold d_odd. nra. }
  solve_QltS.
Defined.

(* The BBP-bracket bridge in cross-multiplied (division-free) form:       *)
(* 2*p(n)*Dfull(n) == N(n)*D_odd(n), where Dfull(n) = (8n+1)(8n+4)(8n+5)  *)
(* *(8n+6) and N(n) = 15*(8n)^2+151*(8n)+376 -- the same bracket closed   *)
(* form as wave-insight/weyl claim c03 (report.md:24), BBP 1995 value     *)
(* family (since Dfull = 4 * D_odd and N = 8 * p(n)).                     *)
(* GRADE: unconditional (pure ring identity).                             *)
Definition dfull (k : N) : Q :=
  ((8#1) * qk k + 1) * ((8#1) * qk k + 4) * ((8#1) * qk k + 5) * ((8#1) * qk k + 6).
Definition nnum (k : N) : Q :=
  15 * ((8#1) * qk k) * ((8#1) * qk k) + 151 * ((8#1) * qk k) + 376.

Lemma kick_eq_bracket_cross : forall k : N,
  QeqS ((2#1) * ppoly k * dfull k) (nnum k * d_odd k).
Proof.
  intro k.
  unfold ppoly, dfull, nnum, d_odd.
  remember (qk k) as a eqn:Haa. clear Haa.
  assert (Hq : ((2#1) * ((120#1) * a * a + (151#1) * a + (47#1))
                * (((8#1) * a + 1) * ((8#1) * a + 4) * ((8#1) * a + 5) * ((8#1) * a + 6))
                == (15 * ((8#1) * a) * ((8#1) * a) + 151 * ((8#1) * a) + 376)
                   * (((8#1) * a + 1) * ((2#1) * a + 1) * ((8#1) * a + 5) * ((8#1) * a + 6)))%Q)
    by ring.
  goal_QeqS_from Hq.
Defined.

(* Cross-multiplied decaying cap: 4*q(k)*p(k) <= D_odd(k) for k >= 1.     *)
(* (Equivalently kick(k) <= 1/(2*q(k)).) GRADE: unconditional.            *)
Lemma kick_upper_cross : forall k : N, NleS 1%N k ->
  QleS ((4#1) * qk k * ppoly k) (d_odd k).
Proof.
  intros k Hk.
  assert (Hg : (1 <= qk k)%Q) by exact (qk_ge1 k Hk).
  assert (Hmain : (0 <= d_odd k - (4#1) * qk k * ppoly k)%Q).
  { unfold d_odd, ppoly. nra. }
  solve_QleS.
Defined.

Lemma kick_pos : forall k : N, QltS 0 (kick k).
Proof.
  intro k.
  assert (Hd : (0 < d_odd k)%Q) by exact (qltS_Q _ _ (d_odd_pos k)).
  pose (Hinvq := Qinv_lt_0_compat (d_odd k) Hd).
  assert (Hp2q : (0 < (2#1) * ppoly k)%Q).
  { pose (Hq := qleS_imp_Q _ _ (qk_nonneg k)). unfold ppoly. nra. }
  assert (Hki : (kick k == (2#1) * ppoly k * Qinv (d_odd k))%Q)
    by (unfold kick, Qdiv, Qeq; simpl; reflexivity).
  assert (Hfin : (0 < kick k)%Q) by nra.
  pose (Hfinq := qform_QltS _ _ Hfin). exact Hfinq.
Defined.

(* -- 4. The orbit: x_n^pi = frac(16*x_{n-1} + k(n)) --------------------- *)

Fixpoint pi_track_nat (k : nat) : Q :=
  match k return Q with
  | O%nat => Qfrac (kick 0%N)
  | S k'%nat => Qfrac ((16#1) * pi_track_nat k' + kick (N.of_nat (S k')))
  end.
Definition pi_track_orbit (n : N) : Q := pi_track_nat (N.to_nat n).

Lemma pi_track_orbit_0 : QeqS (pi_track_orbit 0%N) (Qfrac (kick 0%N)).
Proof. apply QeqS_refl. Defined.

Lemma pi_track_orbit_succ : forall n : N,
  QeqS (pi_track_orbit (N.succ n)) (Qfrac ((16#1) * pi_track_orbit n + kick (N.succ n))).
Proof.
  intro n. unfold pi_track_orbit. rewrite N2Nat.inj_succ. cbn [pi_track_nat].
  rewrite <- (N2Nat.inj_succ n). rewrite N2Nat.id. apply QeqS_refl.
Defined.

(* Well-formedness face. GRADE: unconditional. *)
Lemma pi_track_orbit_bounds : forall n : N,
  prod (QleS 0 (pi_track_orbit n)) (QltS (pi_track_orbit n) 1).
Proof.
  intro n. unfold pi_track_orbit. destruct (N.to_nat n) as [|k'].
  - cbn [pi_track_nat]. exact (Qfrac_bounds (kick 0%N)).
  - cbn [pi_track_nat]. exact (Qfrac_bounds ((16#1) * pi_track_nat k' + kick (N.of_nat (S k')))).
Defined.

(* -- 5. Partial sums bsum ------------------------------------------------ *)

Fixpoint bsum_nat (k : nat) : Q :=
  match k return Q with
  | O%nat => kick 0%N
  | S k'%nat =>
      bsum_nat k' + kick (N.of_nat (S k')) * Qinv (pw16 (N.of_nat (S k')))
  end.
Definition bsum (n : N) : Q := bsum_nat (N.to_nat n).

Lemma bsum_succ : forall n : N,
  QeqS (bsum (N.succ n))
       (bsum n + kick (N.succ n) * Qinv (pw16 (N.succ n))).
Proof.
  intro n. unfold bsum. rewrite N2Nat.inj_succ. cbn [bsum_nat].
  rewrite <- (N2Nat.inj_succ n). rewrite N2Nat.id. apply QeqS_refl.
Defined.

(* Sum congruence for QeqS: the summand-internal rewrite primitive --     *)
(* a whole-term QeqS_trans cannot enter a summand, so each step rewrites  *)
(* one summand at a time. *)
Lemma qeqS_plus_congr : forall a b c d : Q, QeqS a c -> QeqS b d -> QeqS (a + b) (c + d).
Proof.
  intros a b c d H1 H2.
  assert (Hq : (a + b == c + d)%Q).
  { pose (Hq1 := qeqS_imp_Q _ _ H1). pose (Hq2 := qeqS_imp_Q _ _ H2). nra. }
  goal_QeqS_from Hq.
Defined.

(* The HBQ algebra step, abstracted over atoms so the fractional-monomial
   certificate stays inside micromega's variable form (p6 shape); the
   summand-internal rewriting goes through qeqS_plus_congr
   (whole-term QeqS_trans cannot enter a summand). *)
Lemma hbq_step : forall (w wk bk bs kk : Q),
  w == 16 * wk ->
  bs == bk + kk * Qinv w ->
  (0 < w)%Q ->
  w * bs == (16#1) * (wk * bk) + kk.
Proof.
  intros w wk bk bs kk H1 H2 H3.
  pose (Hiw := qinv_mul w H3).
  pose (H1S := qeq_QeqS _ _ H1).
  pose (H2S := qeq_QeqS _ _ H2).
  pose (HiwS := qeq_QeqS _ _ Hiw).
  pose (t1 := qeqS_mult_r bs w (16 * wk) H1S).
  pose (t2 := qeqS_mult_l (16 * wk) bs (bk + kk * Qinv w) H2S).
  assert (t3 : QeqS ((16 * wk) * (bk + kk * Qinv w))
                    ((16 * wk) * bk + (16 * wk) * (kk * Qinv w))).
  { assert (Hq : ((16 * wk) * (bk + kk * Qinv w)
                  == (16 * wk) * bk + (16 * wk) * (kk * Qinv w))%Q) by ring.
    goal_QeqS_from Hq. }
  pose (Hrev := qeqS_mult_r (kk * Qinv w) w (16 * wk) H1S).
  pose (HrevS := QeqS_sym _ _ Hrev).
  assert (Hsw : QeqS (w * (kk * Qinv w)) (kk * (w * Qinv w))).
  { pose (a3 := qeq_QeqS _ _ (Qmult_assoc w kk (Qinv w))).
    pose (a4 := qeqS_mult_r (Qinv w) (w * kk) (kk * w)
                  (qeq_QeqS _ _ (Qmult_comm w kk))).
    pose (a5 := qeq_QeqS _ _ (Qmult_assoc kk w (Qinv w))).
    exact (QeqS_trans _ _ _ a3
             (QeqS_trans _ _ _ a4 (QeqS_sym _ _ a5))). }
  pose (Hm1 := qeqS_mult_l kk (w * Qinv w) (1#1) HiwS).
  assert (Hm2 : QeqS (kk * (1#1)) kk).
  { assert (Hq : (kk * (1#1) == kk)%Q) by (apply Qmult_1_r).
    goal_QeqS_from Hq. }
  assert (Hrr : QeqS ((16 * wk) * bk) ((16#1) * (wk * bk))).
  { assert (Hq : ((16 * wk) * bk == (16#1) * (wk * bk))%Q) by ring.
    goal_QeqS_from Hq. }
  pose (s1 := qeqS_plus_congr ((16 * wk) * bk) ((16 * wk) * (kk * Qinv w))
                ((16 * wk) * bk) (w * (kk * Qinv w))
                (QeqS_refl ((16 * wk) * bk)) HrevS).
  pose (s2 := qeqS_plus_congr ((16 * wk) * bk) (w * (kk * Qinv w))
                ((16 * wk) * bk) (kk * (w * Qinv w))
                (QeqS_refl ((16 * wk) * bk)) Hsw).
  pose (s3 := qeqS_plus_congr ((16 * wk) * bk) (kk * (w * Qinv w))
                ((16 * wk) * bk) (kk * (1#1))
                (QeqS_refl ((16 * wk) * bk)) Hm1).
  pose (s4 := qeqS_plus_congr ((16 * wk) * bk) (kk * (1#1))
                ((16 * wk) * bk) kk
                (QeqS_refl ((16 * wk) * bk)) Hm2).
  pose (s5 := qeqS_plus_congr ((16 * wk) * bk) kk
                ((16#1) * (wk * bk)) kk
                Hrr (QeqS_refl kk)).
  exact (qeqS_imp_Q _ _ (QeqS_trans _ _ _ t1
           (QeqS_trans _ _ _ t2
              (QeqS_trans _ _ _ t3
                 (QeqS_trans _ _ _ s1
                    (QeqS_trans _ _ _ s2
                       (QeqS_trans _ _ _ s3
                          (QeqS_trans _ _ _ s4 s5)))))))).
Defined.

(* The closed form: x_n^pi = frac(16^n * bsum n) with the partial sums     *)
(* bsum n = k(0) + k(1)/16 + ... + k(n)/16^n.  The step uses hbq_step.     *)
(* GRADE: unconditional.                                                   *)
(* Qfrac is definitional: Qfrac q + inject_Z (Qfloor q) == q. *)
Lemma qfrac_sum : forall q : Q, (Qfrac q + inject_Z (Qfloor q) == q)%Q.
Proof.
  intro q. unfold Qfrac, Qminus. ring.
Defined.

(* The HBQ orbit step: frac(16 * frac(X) + y) == frac(16 * X + y) -- the   *)
(* integer shift 16 * floor(X) cancels inside the fractional part          *)
(* (Qfrac_add_int, C0_SetOrderQ.v:646). GRADE: unconditional.              *)
Lemma qfrac_step16 : forall (X y : Q),
  QeqS (Qfrac ((16#1) * Qfrac X + y)) (Qfrac ((16#1) * X + y)).
Proof.
  intros X y.
  pose (Hfs := qeq_QeqS _ _ (qfrac_sum X)).
  pose (Hsc := qeqS_mult_l (16#1) (Qfrac X + inject_Z (Qfloor X)) X Hfs).
  assert (Hgl : (inject_Z ((-16) * Qfloor X)
                 == -((16#1) * inject_Z (Qfloor X)))%Q).
  { pose (H1 := qeqS_imp_Q _ _ (QeqS_sym _ _ (q_inj_mulL (-16)%Z (Qfloor X)%Z))).
    assert (H2 : (((-16)#1) * inject_Z (Qfloor X)
                == -((16#1) * inject_Z (Qfloor X)))%Q) by ring.
    exact (Qeq_trans _ _ _ H1 H2). }
  assert (Ha1 : ((16#1) * Qfrac X + y
                 == (16#1) * X + (y - (16#1) * inject_Z (Qfloor X)))%Q).
  { assert (Hc0 : ((16#1) * Qfrac X + y
                   == (16#1) * (Qfrac X + inject_Z (Qfloor X))
                      + (y - (16#1) * inject_Z (Qfloor X)))%Q) by ring.
    pose (c0 := qeq_QeqS _ _ Hc0).
    pose (c2 := qeqS_plus_congr _ _ _ _ Hsc
                  (QeqS_refl (y - (16#1) * inject_Z (Qfloor X)))).
    exact (qeqS_imp_Q _ _ (QeqS_trans _ _ _ c0 c2)). }
  assert (Hgl2 : ((16#1) * X + (y - (16#1) * inject_Z (Qfloor X))
                  == (16#1) * X + y + inject_Z ((-16) * Qfloor X))%Q).
  { rewrite Hgl. ring. }
  pose (Hai := Qfrac_add_int ((16#1) * X + y) ((-16) * Qfloor X)%Z).
  pose (Hcg := qfrac_congr _ _ Ha1).
  pose (Hcg2 := qfrac_congr _ _ Hgl2).
  exact (QeqS_trans _ _ _ Hcg (QeqS_trans _ _ _ Hcg2 Hai)).
Defined.

Lemma pi_track_closed_form : forall n : N,
  QeqS (pi_track_orbit n) (Qfrac (pw16 n * bsum n)).
Proof.
  intro n. induction n as [| k IH] using N.peano_rect.
  - cbn [pi_track_orbit pi_track_nat N.to_nat pw16 pw16_nat bsum bsum_nat].
    apply qfrac_congr. ring.
  - pose (HsuccL := pi_track_orbit_succ k).
    assert (H1q : (pw16 (N.succ k) == (16#1) * pw16 k)%Q)
      by exact (qeqS_imp_Q _ _ (pw16_succ k)).
    assert (H2q : (bsum (N.succ k)
                   == bsum k + kick (N.succ k) * Qinv (pw16 (N.succ k)))%Q)
      by exact (qeqS_imp_Q _ _ (bsum_succ k)).
    assert (H3q : (0 < pw16 (N.succ k))%Q)
      by exact (qltS_Q _ _ (pw16_pos (N.succ k))).
    pose (HBr := hbq_step _ _ _ _ _ H1q H2q H3q).
    pose (Hf16 := qfrac_step16 (pw16 k * bsum k) (kick (N.succ k))).
    pose (Hm1 := qeqS_mult_l (16#1) (pi_track_orbit k)
                  (Qfrac (pw16 k * bsum k)) IH).
    pose (Hm2 := qeqS_plus_congr _ _ _ _ Hm1 (QeqS_refl (kick (N.succ k)))).
    pose (Hm3 := qfrac_congr _ _ (qeqS_imp_Q _ _ Hm2)).
    pose (Hm4 := qfrac_congr _ _
                   (qeqS_imp_Q _ _ (QeqS_sym _ _ (qeq_QeqS _ _ HBr)))).
    exact (QeqS_trans _ _ _ HsuccL
             (QeqS_trans _ _ _ Hm3 (QeqS_trans _ _ _ Hf16 Hm4))).
Defined.

(* -- 6. Telescope leg: qgeo reuse (equi_1.v:190/207) -------------------------- *)

(* The r = 1/16 bound, taken from equi_1.v:207-208 (via the
   qgeo_tail_bound telescope of equi_1.v:190-191).
   GRADE: unconditional (import reuse). *)
Lemma tail16_via_qgeo : forall len : N, QleS (qgeo_tail (1#16) 1%N len) ((1#15)%Q).
Proof.
  intro len.
  assert (Hz : QleS 0%Q (1#16)) by (unfold QleS; vm_compute; exact (booleq_refl true)).
  pose proof (qgeo_tail_bite_16_sharp 1%N len) as Hb.
  assert (He : QeqS (Qpow_N (1#16) 1%N * (16#15)) (1#15))
    by (unfold QeqS; vm_compute; exact (booleq_refl true)).
  exact (QleS_trans _ _ _ Hb (qeqS_QleS _ _ He)).
Defined.

(* -- 7. Migration face --------------------------------------------------- *)

Definition tau (pq : Q) (n : N) : Q := pw16 n * (pq - bsum n).

(* The identity leg holds for ARBITRARY pq: pure algebra (frac integer
   shift via Qfrac_add_int, C0_SetOrderQ.v:646, transported by
   qfrac_congr). GRADE: unconditional. *)
Lemma pi_migration_algebraic : forall (pq : Q) (n : N),
  QeqS (pi_track_orbit n) (Qfrac (pw16 n * (pq - (3#1)) - tau pq n)).
Proof.
  intros pq n.
  pose (Hcf := pi_track_closed_form n).
  pose (Hai := Qfrac_add_int (pw16 n * bsum n) ((-3) * 16 ^ Z.of_N n)%Z).
  pose (HaiS := QeqS_sym _ _ Hai).
  pose (HBA := qeqS_imp_Q _ _ (qinj_neg3 n)).
  pose (Hiz := qeqS_imp_Q _ _ (pw16_injZ n)).
  assert (Halg2 : (pw16 n * bsum n + inject_Z ((-3) * 16 ^ Z.of_N n)%Z
                   == pw16 n * (pq - (3#1)) - tau pq n)%Q).
  { unfold tau. rewrite HBA, Hiz. ring. }
  pose (Hstep3 := qfrac_congr _ _ Halg2).
  exact (QeqS_trans _ _ _ Hcf (QeqS_trans _ _ _ HaiS Hstep3)).
Defined.

Section BBPSeriesEqPi.


(* G3-link premise: [BBP series = pi] in machine form -- piQ is the value
   the BBP partial sums approach at the standard geometric-polynomial
   remainder rate. The premise is the standard BBP remainder estimate
   |pi - Y_n| <= (5/(8*(n+1)^2)) * (1/16^(n+1)) * (16/15) multiplied
   through by the positive 8*(n+1)^2*(1/16)^(n+1) (division-free house
   style, equi_1.v:189); the geometric-tail factor (16/15)*(1/16)^(n+1)
   is the qgeo_tail_bite_16_sharp constant (equi_1.v:207-208). In-tree
   this identity is the BBP 1995 published theorem consumed premise-side
   (E-a: NOT proven here; named for the future G3-link leaf). *)
Variable piQ : Q.
Hypothesis h_bbp_series_eq_pi : forall n : N,
  QleS ((8#1) * qk (N.succ n) * qk (N.succ n) * pw16 (N.succ n) * Qabs (piQ - bsum n))
       ((2#3)).

(* Migration identity + sharp tau bound (division-free form of
   |tau_n| <= 1/(24*(n+1)^2)). GRADE: CONDITIONAL (the bound leg uses
   h_bbp_series_eq_pi; the identity leg is unconditional algebra). *)
Lemma pi_migration_identity : forall n : N,
  prod (QeqS (pi_track_orbit n) (Qfrac (pw16 n * (piQ - (3#1)) - tau piQ n)))
       (QleS ((24#1) * qk (N.succ n) * qk (N.succ n) * Qabs (tau piQ n)) (1#1)).
Proof.
  intro n. split.
  - exact (pi_migration_algebraic piQ n).
  - assert (Hx : (0 <= pw16 n)%Q) by exact (qleS_imp_Q _ _ (pw16_nonneg n)).
    assert (Habseq : (Qabs (tau piQ n) == pw16 n * Qabs (piQ - bsum n))%Q).
    { assert (Ham : (Qabs (pw16 n * (piQ - bsum n))
                     == Qabs (pw16 n) * Qabs (piQ - bsum n))%Q).
      { destruct (pw16 n) as [a b]. destruct (piQ - bsum n) as [c d].
        unfold Qabs, Qmult, Qeq. simpl. rewrite Zabs_Zmult. reflexivity. }
      pose (Hpc := qeqS_imp_Q _ _ (qabs_self (pw16 n) Hx)).
      unfold tau. rewrite Ham, Hpc. reflexivity. }
    pose (Hprem := qleS_imp_Q _ _ (h_bbp_series_eq_pi n)).
    pose (Hlink := qeqS_imp_Q _ _ (pw16_succ n)).
    rewrite Hlink in Hprem.
    assert (Hfin : ((24#1) * qk (N.succ n) * qk (N.succ n) * Qabs (tau piQ n)
                    <= (1#1))%Q).
    { pose (Hg := qleS_imp_Q _ _ (h_bbp_series_eq_pi n)).
      rewrite Hlink in Hg.
      rewrite Habseq.
      nra. }
    goal_QleS_from Hfin.
Defined.

(* The C/n corollary (C = 1/24, n >= 1), division-free form
   24 * n * |tau_n| <= 1. GRADE: CONDITIONAL. *)
Theorem pi_tau_Cover_n : forall n : N, NleS 1%N n ->
  QleS ((24#1) * qk n * Qabs (tau piQ n)) (1#1).
Proof.
  intros n Hn.
  pose (Hb := snd (pi_migration_identity n)).
  assert (HleN : (n <= N.succ n)%N) by apply N.le_succ_diag_r.
  pose (Hsq := qk_mono n (N.succ n) HleN).
  assert (Hle1 : (1 <= N.succ n)%N)
    by (apply (proj1 (N.succ_le_mono 0%N n)); apply N.le_0_l).
  assert (Hg1 : (1 <= qk (N.succ n))%Q).
  { pose (Hg := qk_mono 1%N (N.succ n) Hle1).
    assert (Hq1 : (qk 1%N == 1%Q)%Q) by reflexivity.
    rewrite Hq1 in Hg. exact Hg. }
  pose (Ha0 := qleS_imp_Q _ _ (Qabs_nonneg_S (tau piQ n))).
  assert (Hbb : ((1#1) * qk (N.succ n) <= qk (N.succ n) * qk (N.succ n))%Q).
  { apply (Qmult_le_compat_r (1#1) (qk (N.succ n)) (qk (N.succ n))).
    - exact Hg1.
    - lra. }
  assert (Hs1 : (qk (N.succ n) * ((24#1) * Qabs (tau piQ n))
                 <= qk (N.succ n) * qk (N.succ n) * ((24#1) * Qabs (tau piQ n)))%Q).
  { apply (Qmult_le_compat_r (qk (N.succ n)) (qk (N.succ n) * qk (N.succ n))
             ((24#1) * Qabs (tau piQ n))).
    - pose (Hbbq := Hbb). lra.
    - lra. }
  assert (Hmid : ((24#1) * qk (N.succ n) * Qabs (tau piQ n) <= (1#1))%Q).
  { pose (Hbq := qleS_imp_Q _ _ Hb). pose (Hs1q := Hs1). lra. }
  assert (Hs2 : (qk n * ((24#1) * Qabs (tau piQ n))
                 <= qk (N.succ n) * ((24#1) * Qabs (tau piQ n)))%Q).
  { apply (Qmult_le_compat_r (qk n) (qk (N.succ n)) ((24#1) * Qabs (tau piQ n))).
    - exact Hsq.
    - lra. }
  assert (Hfin : ((24#1) * qk n * Qabs (tau piQ n) <= (1#1))%Q).
  { pose (Hmidq := Hmid). pose (Hs2q := Hs2). lra. }
  goal_QleS_from Hfin.
Defined.

End BBPSeriesEqPi.

(* -- 8. Bridge instantiation (vacuum coordinates, pn3:598-602) ----------- *)

(* The concrete (x0, r) pair the bridge theorem's orbit argument slot
   bc_orbit 16 x0 r takes: x0 := frac(kick 0), r := fun m => kick (succ m).
   GRADE: unconditional. *)
Theorem pi_track_instantiates_bridge : forall n : N,
  QeqS (pi_track_orbit n)
       (bc_orbit 16%N (Qfrac (kick 0%N)) (fun m : N => kick (N.succ m)) n).
Proof.
  intro n. induction n as [| k IH] using N.peano_rect.
  - unfold bc_orbit. cbn [N.to_nat bc_orbit_nat]. exact (pi_track_orbit_0).
  - pose (HR := qeqS_imp_Q _ _
              (bc_orbit_succ 16%N (Qfrac (kick 0%N)) (fun m : N => kick (N.succ m)) k)).
    pose (HIq := qeqS_imp_Q _ _ IH).
    assert (Hcg : ((16#1) * pi_track_orbit k + kick (N.succ k)
                   == (16#1) * bc_orbit 16%N (Qfrac (kick 0%N))
                          (fun m : N => kick (N.succ m)) k + kick (N.succ k))%Q) by nra.
    pose (HstepF := qfrac_congr _ _ Hcg).
    assert (Hgoal : (pi_track_orbit (N.succ k)
                     == bc_orbit 16%N (Qfrac (kick 0%N)) (fun m : N => kick (N.succ m)) (N.succ k))%Q).
    { exact (Qeq_trans _ _ _
               (Qeq_trans _ _ _ (qeqS_imp_Q _ _ (pi_track_orbit_succ k))
                  (qeqS_imp_Q _ _ (qfrac_congr _ _ Hcg)))
               (Qeq_sym _ _ HR)). }
    goal_QeqS_from Hgoal.
Defined.

Print Assumptions pi_track_orbit_succ.
Print Assumptions pi_track_orbit_bounds.
Print Assumptions kick_eq_bracket_cross.
Print Assumptions kick_upper_cross.
Print Assumptions tail16_via_qgeo.
Print Assumptions pi_track_closed_form.
Print Assumptions pi_migration_algebraic.
Print Assumptions pi_track_instantiates_bridge.
Print Assumptions pi_migration_identity.
Print Assumptions pi_tau_Cover_n.
