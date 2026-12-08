(* =========================================================================
   Mission: pn7_vacuum_map, the unified mu-hit structure theorem and the
   vacuum-band map face for base-b digit structures.  A small-target hit
   (a rational P/Q with Q <= b^M and |x - P/Q| <= b^-(M+L) * K_tail,
   carried in positive b-powers) is turned, under the separation premise
   q^sigma * dval(p,q)^tau >= c0, into the structure-size upper bound
   L*tau < (sigma - tau)*M + C, where C is an explicit integer constant
   of c0, b, K_tail, tau.  Three structure instances follow by one-step
   instantiation: a zero run at positions M+1..M+L (denominator b^M; the
   run never reduces the denominator, no b^(M-L) step), a length-L block
   repeated K times near a period position (denominator (b^L-1)*b^M <=
   b^(M+L), the b^(LK)-1 <= b^LK form), and a length-L block copying its
   own first L digits (denominator b^M - 1).  The vacuum-band map face
   records, per scale M, the pair of the proven prohibition line
   (sigma - tau)*M + C and the reference prediction line log_b M; the
   band between the two lines is the current cognition vacuum: this leaf
   casts only the prohibition line as a theorem, the prediction line is
   an annotation and carries no theorem.
   Dependencies: Rocq Stdlib only (QArith, Qring, ZArith, Arith, Lia,
   Lqa, Qpower).
   References: tau-power discretization discipline of the certified
   linear-form criterion for irrationality measures; Bugeaud,
   Distribution Modulo One and Diophantine Approximation.
   Constructivity: zero axioms and zero declaration faces; every premise
   is an explicit forall argument; statements are Set-carried through
   the local QleT/QltT/ZltT inductive carriers; exponents are integer
   throughout; all proofs are Defined.
   Build: coqc -native-compiler no -bytecode-compiler yes
          -Q . "" pn7_vacuum_map.v
   ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import Qring.
From Stdlib Require Import ZArith Arith.Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import Lqa.
From Stdlib Require Import Qpower.

Open Scope Q_scope.

(* ------------------------------------------------------------------------- *)
(* 1. Set-Carried Order and Equality Carriers                                *)
(* ------------------------------------------------------------------------- *)

Inductive pn7_QleT (x y : Q) : Set :=
  pn7_QleT_i : x <= y -> pn7_QleT x y.

Inductive pn7_QltT (x y : Q) : Set :=
  pn7_QltT_i : x < y -> pn7_QltT x y.

Inductive pn7_QeqT (x y : Q) : Set :=
  pn7_QeqT_i : x == y -> pn7_QeqT x y.

Inductive pn7_ZltT (x y : Z) : Set :=
  pn7_ZltT_i : (x < y)%Z -> pn7_ZltT x y.

Inductive pn7_ZleT (x y : Z) : Set :=
  pn7_ZleT_i : (x <= y)%Z -> pn7_ZleT x y.

Inductive pn7_ZeqT (x y : Z) : Set :=
  pn7_ZeqT_i : x = y -> pn7_ZeqT x y.

Inductive pn7_and2 (S1 S2 : Set) : Set :=
  pn7_and2_i : S1 -> S2 -> pn7_and2 S1 S2.

Lemma pn7_and2_elims : forall S1 S2 : Set, pn7_and2 S1 S2 -> prod S1 S2.
Proof. intros S1 S2 H. destruct H as [H1 H2]. exact (H1, H2). Defined.

Lemma pn7_zlt_elim : forall x y : Z, pn7_ZltT x y -> (x < y)%Z.
Proof. intros x y H. destruct H as [H]. exact H. Defined.

Lemma pn7_zle_elim : forall x y : Z, pn7_ZleT x y -> (x <= y)%Z.
Proof. intros x y H. destruct H as [H]. exact H. Defined.

Lemma pn7_zeq_elim : forall x y : Z, pn7_ZeqT x y -> x = y.
Proof. intros x y H. destruct H as [H]. exact H. Defined.

Lemma pn7_qeq_elim : forall x y : Q, pn7_QeqT x y -> x == y.
Proof. intros x y H. destruct H as [H]. exact H. Defined.

Lemma pn7_qle_elim : forall x y : Q, pn7_QleT x y -> (x <= y)%Q.
Proof. intros x y H. destruct H as [H]. exact H. Defined.

Lemma pn7_qlt_elim : forall x y : Q, pn7_QltT x y -> (x < y)%Q.
Proof. intros x y H. destruct H as [H]. exact H. Defined.

Lemma pn7_zlt_intro : forall x y : Z, (x < y)%Z -> pn7_ZltT x y.
Proof. intros x y H. apply pn7_ZltT_i. exact H. Defined.

Lemma pn7_qeq_intro : forall x y : Q, x == y -> pn7_QeqT x y.
Proof. intros x y H. apply pn7_QeqT_i. exact H. Defined.

Lemma pn7_zle_Qle : forall x y : Z, (x <= y)%Z -> pn7_QleT (inject_Z x) (inject_Z y).
Proof.
  intros x y H. apply pn7_QleT_i. unfold Qle, inject_Z.
  destruct x as [|px|px]; destruct y as [|py|py]; cbn; lia.
Defined.

Lemma pn7_zlt_Qlt : forall z : Z, (0 < z)%Z -> pn7_QltT 0 (inject_Z z).
Proof.
  intros z H. apply pn7_QltT_i. unfold Qlt, inject_Z.
  destruct z as [|pz|pz]; cbn in H |-; cbn; lia.
Defined.

Lemma pn7_zlt_raw : forall z : Z, (0 < z)%Z -> (0 < inject_Z z)%Q.
Proof.
  intros z H. destruct (pn7_zlt_Qlt z H) as [Hq]. exact Hq.
Defined.

Lemma pn7_mult_le_mono_l : forall (x y : Q), (0 <= x)%Q -> (1 <= y)%Q ->
  pn7_QleT x (x * y).
Proof.
  intros x y Hx Hy. apply pn7_QleT_i.
  rewrite <- (Qmult_1_l x) at 1.
  rewrite (Qmult_comm x y).
  apply Qmult_le_compat_r.
  - exact Hy.
  - exact Hx.
Defined.

Lemma pn7_inject_lt : forall n m : Z, (n < m)%Z -> (inject_Z n < inject_Z m)%Q.
Proof.
  intros n m H. unfold Qlt, inject_Z. cbn. rewrite !Z.mul_1_r. exact H.
Defined.

Lemma pn7_inject_sub1 : forall z : Z, pn7_QeqT (inject_Z (z - 1)) (inject_Z z - 1).
Proof.
  intros z. apply pn7_QeqT_i.
  unfold Qeq, Qminus, Qplus, Qopp, inject_Z. cbn [Qnum Qden].
  rewrite !Z.mul_1_r, ?Z.mul_1_l. lia.
Defined.

Lemma pn7_Qnum_eta : forall x : Q,
  x == inject_Z (Qnum x) / inject_Z (Z.pos (Qden x)).
Proof.
  intros [xn xd]. cbn [Qnum Qden]. exact (Qmake_Qdiv xn xd).
Defined.

Lemma pn7_Qnum_inject : forall z : Z, Qnum (inject_Z z) = z.
Proof. intros z. reflexivity. Defined.

Lemma pn7_QDen_inject : forall z : Z, QDen (inject_Z z) = 1%Z.
Proof. intros z. reflexivity. Defined.

Lemma pn7_zle_raw : forall x y : Z, (x <= y)%Z -> (inject_Z x <= inject_Z y)%Q.
Proof.
  intros x y H. destruct (pn7_zle_Qle x y H) as [Hq]. exact Hq.
Defined.

Lemma pn7_div_self_le : forall (a q : Q), (0 <= a)%Q -> (1 <= q)%Q ->
  pn7_QleT (a / q) a.
Proof.
  intros a q Ha Hq. apply pn7_QleT_i.
  rewrite <- (Qmult_1_r a) at 2.
  apply (Qle_trans (a / q) (a * / q) (a * 1)).
  - apply Qle_refl.
  - rewrite (Qmult_comm a (/ q)).
    rewrite <- (Qmult_comm 1 a).
    apply (Qmult_le_compat_r (/ q) 1 a).
    + assert (Hz1 : (0 < 1)%Z) by lia.
      assert (Hq0 : (0 < 1)%Q) by exact (pn7_zlt_raw 1%Z Hz1).
      assert (H1 : (1 <= 1 * q)%Q) by (rewrite Qmult_1_l; exact Hq).
      assert (Hqp : (0 < q)%Q) by exact (Qlt_le_trans 0 1 q Hq0 Hq).
      pose proof (Qle_shift_inv_r q 1%Q Hqp H1) as Hs.
      exact Hs.
    + exact Ha.
Defined.

(* ------------------------------------------------------------------------- *)
(* 2. Base-b Power Machinery (Positive-Power Discretization)                 *)
(* ------------------------------------------------------------------------- *)

(* All b-powers are carried by Qpower at integer exponents; the bridge
   to Z-powers holds on the nonnegative exponent domain, so every
   exponent manipulation below stays inside the integers. *)
Definition pn7_powQ (b n : Z) : Q := Qpower (inject_Z b) n.

Lemma pn7_powQ_inject : forall (b n : Z), (0 <= b)%Z -> (0 <= n)%Z ->
  pn7_QeqT (pn7_powQ b n) (inject_Z (b ^ n)%Z).
Proof.
  intros b n Hb Hn. apply pn7_QeqT_i. unfold pn7_powQ.
  apply Qeq_sym. apply Zpower_Qpower. exact Hn.
Defined.

Lemma pn7_powQ_pos : forall (b n : Z), (2 <= b)%Z -> (0 <= n)%Z ->
  pn7_QltT 0 (pn7_powQ b n)%Q.
Proof.
  intros b n Hb Hn. apply pn7_QltT_i.
  pose proof (pn7_powQ_inject b n ltac:(lia) Hn) as H1.
  destruct H1 as [H1].
  rewrite H1. apply pn7_zlt_raw. apply Z.pow_pos_nonneg; lia.
Defined.

Lemma pn7_powQ_add : forall (b n m : Z), (2 <= b)%Z -> (0 <= n)%Z -> (0 <= m)%Z ->
  pn7_QeqT (pn7_powQ b (n + m)%Z) (pn7_powQ b n * pn7_powQ b m)%Q.
Proof.
  intros b n m Hb Hn Hm. apply pn7_QeqT_i.
  pose proof (pn7_powQ_inject b (n + m)%Z ltac:(lia) (Z.add_nonneg_nonneg n m Hn Hm)) as Ha.
  pose proof (pn7_powQ_inject b n ltac:(lia) Hn) as Hb1.
  pose proof (pn7_powQ_inject b m ltac:(lia) Hm) as Hb2.
  destruct Ha as [Ha].
  destruct Hb1 as [Hb1].
  destruct Hb2 as [Hb2].
  rewrite Ha, Hb1, Hb2.
  rewrite Z.pow_add_r by lia.
  rewrite inject_Z_mult. reflexivity.
Defined.

Lemma pn7_powQ_mono : forall (b n m : Z), (2 <= b)%Z -> (0 <= n)%Z -> (n <= m)%Z ->
  pn7_QleT (pn7_powQ b n) (pn7_powQ b m)%Q.
Proof.
  intros b n m Hb Hn Hnm. apply pn7_QleT_i.
  pose proof (pn7_powQ_inject b n ltac:(lia) Hn) as H1.
  pose proof (pn7_powQ_inject b m ltac:(lia) ltac:(lia)) as H2.
  destruct H1 as [H1].
  destruct H2 as [H2].
  rewrite H1, H2. apply pn7_zle_Qle. apply Z.pow_le_mono_r; lia.
Defined.

Lemma pn7_powQ_collapse : forall (b n m : Z), (2 <= b)%Z -> (0 <= n)%Z -> (0 <= m)%Z ->
  pn7_QeqT (Qpower (pn7_powQ b n) m) (pn7_powQ b (n * m)%Z).
Proof.
  intros b n m Hb Hn Hm. apply pn7_QeqT_i.
  assert (H1 : Qpower (inject_Z b) n == inject_Z (b ^ n)%Z)
    by (apply pn7_qeq_elim; apply pn7_powQ_inject; lia).
  rewrite H1.
  rewrite <- (Zpower_Qpower (b ^ n) m ltac:(lia)).
  rewrite <- Z.pow_mul_r by lia.
  pose proof (pn7_qeq_elim _ _
     (pn7_powQ_inject b (n * m)%Z ltac:(lia)
        ltac:(apply Z.mul_nonneg_nonneg; lia))) as Hx.
  rewrite Hx. reflexivity.
Defined.

Lemma pn7_Qpow_mono : forall (y x : Q) (n : Z),
  (0 <= y)%Q -> (y <= x)%Q -> (0 <= n)%Z ->
  pn7_QleT (Qpower y n) (Qpower x n)%Q.
Proof.
  intros y x n Hy Hyx Hn. apply pn7_QleT_i.
  destruct (Qeq_dec y 0) as [Hy0 | Hy0].
  - (* zero base: 0^n == 0 for n >= 1, and 1 <= 1 for n = 0 *)
    rewrite Hy0.
    destruct (Z_le_gt_dec 1 n) as [Hn1 | Hn0].
    + rewrite (Qpower_0 n ltac:(lia)).
      apply Qpower_0_le.
      rewrite Hy0 in Hyx. exact Hyx.
    + assert (Hn0' : (n = 0)%Z) by lia.
      rewrite Hn0', !Qpower_0_r.
      apply Qle_refl.
  - (* positive base: the tau-power monotonicity chain *)
    assert (Hyy : (y * / y == 1)%Q) by (apply Qmult_inv_r; exact Hy0).
    assert (Hr1 : (1 <= x * / y)%Q).
    { rewrite <- Hyy.
      apply (Qmult_le_compat_r y x (/ y)).
      - exact Hyx.
      - apply Qinv_le_0_compat. exact Hy. }
    assert (Ht0 : (0 <= n)%Z) by lia.
    assert (Hrp : (1 <= Qpower x n * Qpower (/ y) n)%Q).
    { pose proof (Qpower_1_le (x * / y) n Hr1 Ht0) as H0.
      rewrite Qmult_power in H0. exact H0. }
    assert (Hpinv : (Qpower (/ y) n * Qpower y n == 1)%Q).
    { rewrite <- (Qmult_power (/ y) y n).
      rewrite (Qmult_comm (/ y) y), Hyy.
      apply Qpower_1. }
    assert (Hone : (0 < (1 # 1))%Q) by exact (pn7_zlt_raw 1%Z ltac:(lia)).
    assert (Hmul : (Qpower y n * (1 # 1) <= Qpower x n * (1 # 1))%Q).
    { pose proof (Qmult_le_compat_r (1 # 1) (Qpower x n * Qpower (/ y) n)
                    (Qpower y n) Hrp (Qpower_0_le y n Hy)) as Hm.
      rewrite <- (Qmult_assoc (Qpower x n) (Qpower (/ y) n) (Qpower y n)) in Hm.
      rewrite Hpinv in Hm.
      rewrite (Qmult_comm (1 # 1) (Qpower y n)) in Hm.
      exact Hm. }
    apply (Qmult_lt_0_le_reg_r (Qpower y n) (Qpower x n) (1 # 1) Hone Hmul).
Defined.

(* ------------------------------------------------------------------------- *)
(* 3. Decision-Face Helpers for Injected Integer Ratios                      *)
(* ------------------------------------------------------------------------- *)

Lemma pn7_zdiv_mul : forall (n : Z) (d : positive) (m : Z),
  inject_Z n / inject_Z (Z.pos d) * inject_Z m ==
  inject_Z (n * m) / inject_Z (Z.pos d)%Z.
Proof.
  intros n d m.
  rewrite <- (Qmake_Qdiv (n * m) d).
  unfold Qeq, Qdiv, Qmult, Qinv, inject_Z. cbn [Qnum Qden].
  rewrite !Z.mul_1_r, ?Z.mul_1_l.
  lia.
Defined.

Lemma pn7_zdivq_mul : forall (n : Z) (w : Q), ~ w == 0 ->
  inject_Z n / w * w == inject_Z n.
Proof.
  intros n w Hw.
  rewrite (Qmult_comm (inject_Z n / w) w).
  rewrite Qmult_div_r by exact Hw.
  reflexivity.
Defined.

Lemma pn7_zdiv2_mul : forall (n : Z) (d1 : positive) (m : Z) (d2 : positive),
  inject_Z n / inject_Z (Z.pos d1) * (inject_Z m / inject_Z (Z.pos d2)) ==
  inject_Z (n * m) / inject_Z (Z.pos (d1 * d2))%Z.
Proof.
  intros n d1 m d2.
  rewrite <- (Qmake_Qdiv (n * m) (d1 * d2)).
  unfold Qeq, Qdiv, Qmult, Qinv, inject_Z. cbn [Qnum Qden].
  rewrite !Z.mul_1_r, !Pos2Z.inj_mul, !Z.mul_1_l.
  lia.
Defined.

Lemma pn7_lt_split : forall n a d : Z,
  (0 < d)%Z -> (n * d < a)%Z -> pn7_QltT (inject_Z n) (inject_Z a / inject_Z d)%Q.
Proof.
  intros n a d Hd0 Hd. apply pn7_QltT_i.
  apply (Qlt_shift_div_l (inject_Z n) (inject_Z a) (inject_Z d)).
  - destruct (pn7_zlt_Qlt d Hd0) as [Hq]. exact Hq.
  - rewrite <- inject_Z_mult. apply pn7_inject_lt. exact Hd.
Defined.

Lemma pn7_le_split : forall n a d : Z,
  (0 < d)%Z -> (a <= n * d)%Z -> pn7_QleT (inject_Z a / inject_Z d) (inject_Z n)%Q.
Proof.
  intros n a d Hd0 Hd. apply pn7_QleT_i.
  apply (Qle_shift_div_r (inject_Z a) (inject_Z d) (inject_Z n)).
  - destruct (pn7_zlt_Qlt d Hd0) as [Hq]. exact Hq.
  - rewrite <- inject_Z_mult. apply pn7_zle_Qle. exact Hd.
Defined.

Lemma pn7_ratio_lt : forall (n : Z) (d : positive) (w : Q),
  (0 < w)%Q -> (Z.pos d * QDen w < n * Qnum w)%Z ->
  pn7_QltT 1 (inject_Z n / inject_Z (Z.pos d) * w)%Q.
Proof.
  intros n d w Hw0 Hp.
  destruct w as [wn wd].
  apply pn7_QltT_i. unfold Qlt, Qdiv, Qmult, Qinv, inject_Z.
  cbv [Qnum Qden] in Hp.
  cbv [Qnum Qden].
  rewrite ?Z.mul_1_l, ?Z.mul_1_r, !Pos2Z.inj_mul, ?Z.mul_1_l, ?Z.mul_1_r.
  exact Hp.
Defined.

(* ------------------------------------------------------------------------- *)
(* 4. The Explicit Hit Constant C(c0, b, K_tail) and Its Certificate         *)
(* ------------------------------------------------------------------------- *)

Definition hit_C (b tau : Z) (c0 Kt : Q) : Z :=
  tau * Z.succ (Z.log2 (Z.max 1 (Qnum Kt)))%Z +
  Z.succ (Z.log2 (Z.max 1 (Z.pos (Qden c0))))%Z.

Lemma pn7_hit_C_ge0 : forall (b tau : Z) (c0 Kt : Q), (1 <= tau)%Z ->
  (0 <= hit_C b tau c0 Kt)%Z.
Proof.
  intros b tau c0 Kt Htau.
  assert (H1 : (0 <= Z.succ (Z.log2 (Z.max 1 (Qnum Kt))))%Z).
  { pose proof (Z.log2_nonneg (Z.max 1 (Qnum Kt))) as Hn. lia. }
  assert (H2 : (0 <= Z.succ (Z.log2 (Z.max 1 (Z.pos (Qden c0)))))%Z).
  { pose proof (Z.log2_nonneg (Z.max 1 (Z.pos (Qden c0)))) as Hn. lia. }
  unfold hit_C.
  assert (Hm : (0 <= tau * Z.succ (Z.log2 (Z.max 1 (Qnum Kt))))%Z)
    by (apply Z.mul_nonneg_nonneg; lia).
  lia.
Defined.

Lemma pn7_hit_C_cert : forall (b tau : Z) (c0 Kt : Q),
  (2 <= b)%Z -> (1 <= tau)%Z -> (0 < c0)%Q -> (0 < Kt)%Q ->
  pn7_QltT (Qpower Kt tau) (c0 * pn7_powQ b (hit_C b tau c0 Kt))%Q.
Proof.
  intros b tau c0 Kt Hb Htau Hc0 HKt.
  assert (HnumKt : (1 <= Qnum Kt)%Z) by (unfold Qlt in HKt; cbn [Qnum Qden] in HKt; lia).
  assert (HC1p : (0 < tau * Z.succ (Z.log2 (Z.max 1 (Qnum Kt))))%Z).
  { pose proof (Z.log2_nonneg (Z.max 1 (Qnum Kt))) as Hn. lia. }
  assert (HC1nn : (0 <= Z.succ (Z.log2 (Z.max 1 (Qnum Kt))))%Z).
  { pose proof (Z.log2_nonneg (Z.max 1 (Qnum Kt))) as Hn. lia. }
  assert (HC2nn : (0 <= Z.succ (Z.log2 (Z.max 1 (Z.pos (Qden c0)))))%Z).
  { pose proof (Z.log2_nonneg (Z.max 1 (Z.pos (Qden c0)))) as Hn. lia. }
  assert (HlogK2 : Z.log2 (Z.max 1 (Qnum Kt)) = Z.log2 (Qnum Kt)).
  { rewrite Z.max_r by lia. reflexivity. }
  assert (HlogD2 : Z.log2 (Z.max 1 (Z.pos (Qden c0))) = Z.log2 (Z.pos (Qden c0))).
  { rewrite Z.max_r by lia. reflexivity. }
  assert (Hc1 : (Qnum Kt < b ^ Z.succ (Z.log2 (Z.max 1 (Qnum Kt))))%Z).
  { pose proof (Z.log2_spec (Qnum Kt) ltac:(lia)) as HspecK.
    destruct HspecK as [_ Hlt].
    apply (Z.lt_le_trans (Qnum Kt) (2 ^ Z.succ (Z.log2 (Qnum Kt)))
             (b ^ Z.succ (Z.log2 (Z.max 1 (Qnum Kt))))).
    - exact Hlt.
    - apply Z.pow_le_mono; lia. }
  assert (Hc2 : (Z.pos (Qden c0) < b ^ Z.succ (Z.log2 (Z.max 1 (Z.pos (Qden c0)))))%Z).
  { pose proof (Z.log2_spec (Z.pos (Qden c0)) ltac:(apply Pos2Z.is_pos)) as HspecD.
    destruct HspecD as [_ Hlt].
    apply (Z.lt_le_trans (Z.pos (Qden c0)) (2 ^ Z.succ (Z.log2 (Z.pos (Qden c0))))
             (b ^ Z.succ (Z.log2 (Z.max 1 (Z.pos (Qden c0)))))).
    - exact Hlt.
    - apply Z.pow_le_mono; lia. }
  assert (HC2pos : (0 < pn7_powQ b (Z.succ (Z.log2 (Z.max 1 (Z.pos (Qden c0))))))%Q).
  { destruct (pn7_powQ_pos b (Z.succ (Z.log2 (Z.max 1 (Z.pos (Qden c0))))) Hb HC2nn)
      as [Hx]. exact Hx. }
  (* 1 < c0 * b^C2 through the ratio helper *)
  assert (Hnumc0 : (1 <= Qnum c0)%Z) by (unfold Qlt in Hc0; cbn [Qnum Qden] in Hc0; lia).
  assert (Hlt2 : pn7_QltT 1 (c0 * pn7_powQ b (Z.succ (Z.log2 (Z.max 1 (Z.pos (Qden c0))))))).
  { apply pn7_QltT_i.
    rewrite (pn7_qeq_elim _ _
      (pn7_powQ_inject b (Z.succ (Z.log2 (Z.max 1 (Z.pos (Qden c0))))) ltac:(lia) HC2nn)).
    assert (Hm : (b ^ Z.succ (Z.log2 (Z.max 1 (Z.pos (Qden c0)))) <=
                  Qnum c0 * b ^ Z.succ (Z.log2 (Z.max 1 (Z.pos (Qden c0)))))%Z)
      by (apply Z.le_trans with (m := (1 * b ^ Z.succ (Z.log2 (Z.max 1 (Z.pos (Qden c0)))))%Z);
          [lia | apply Z.mul_le_mono_nonneg_r; lia]).
    unfold Qlt, Qmult, inject_Z. cbn [Qnum Qden].
    lia. }
  destruct Hlt2 as [Hlt2].
  (* Kt^tau <= b^(C1 * tau) by base monotonicity of the tau-power *)
  assert (Hbound1 : pn7_QleT Kt (pn7_powQ b (Z.succ (Z.log2 (Z.max 1 (Qnum Kt)))))).
  { apply pn7_QleT_i.
    rewrite (pn7_qeq_elim _ _
      (pn7_powQ_inject b (Z.succ (Z.log2 (Z.max 1 (Qnum Kt)))) ltac:(lia) HC1nn)).
    assert (Hbm : (b ^ Z.succ (Z.log2 (Z.max 1 (Qnum Kt))) <=
                  b ^ Z.succ (Z.log2 (Z.max 1 (Qnum Kt))) * QDen Kt)%Z).
    { apply (Z.le_trans (b ^ Z.succ (Z.log2 (Z.max 1 (Qnum Kt))))
               (b ^ Z.succ (Z.log2 (Z.max 1 (Qnum Kt))) * 1)
               (b ^ Z.succ (Z.log2 (Z.max 1 (Qnum Kt))) * QDen Kt)).
      - lia.
      - apply Z.mul_le_mono_nonneg_l; lia. }
    unfold Qle, Qmult, inject_Z. cbn [Qnum Qden].
    lia. }
  pose proof (pn7_qle_elim _ _ Hbound1) as Hb1.
  assert (Hmono : (Qpower Kt tau <=
                   Qpower (pn7_powQ b (Z.succ (Z.log2 (Z.max 1 (Qnum Kt))))) tau)%Q)
    by (apply pn7_Qpow_mono; [exact (Qlt_le_weak 0 Kt HKt) | exact Hb1 | lia]).
  assert (Hcoll : pn7_QeqT (Qpower (pn7_powQ b (Z.succ (Z.log2 (Z.max 1 (Qnum Kt))))) tau)
                           (pn7_powQ b ((Z.succ (Z.log2 (Z.max 1 (Qnum Kt)))) * tau))).
  { apply pn7_powQ_collapse; lia. }
  destruct Hcoll as [Hcoll].
  rewrite Hcoll in Hmono.
  assert (HcomM : ((Z.succ (Z.log2 (Z.max 1 (Qnum Kt)))) * tau =
                  tau * Z.succ (Z.log2 (Z.max 1 (Qnum Kt))))%Z) by ring.
  rewrite HcomM in Hmono.
  (* assemble: Kt^tau < c0 * b^(tau*C1 + C2) *)
  unfold hit_C.
  assert (Hprod : pn7_QeqT (pn7_powQ b (tau * Z.succ (Z.log2 (Z.max 1 (Qnum Kt))) +
                              Z.succ (Z.log2 (Z.max 1 (Z.pos (Qden c0))))))
                           (pn7_powQ b (tau * Z.succ (Z.log2 (Z.max 1 (Qnum Kt)))) *
                            pn7_powQ b (Z.succ (Z.log2 (Z.max 1 (Z.pos (Qden c0))))))).
  { apply pn7_powQ_add; lia. }
  destruct Hprod as [Hprod].
  apply pn7_QltT_i.
  rewrite Hprod.
  assert (Hrw : (pn7_powQ b (tau * Z.succ (Z.log2 (Z.max 1 (Qnum Kt)))) *
                 (c0 * pn7_powQ b (Z.succ (Z.log2 (Z.max 1 (Z.pos (Qden c0))))))) ==
                (c0 * (pn7_powQ b (tau * Z.succ (Z.log2 (Z.max 1 (Qnum Kt)))) *
                       pn7_powQ b (Z.succ (Z.log2 (Z.max 1 (Z.pos (Qden c0)))))))%Q) by ring.
  rewrite <- Hrw.
  destruct (pn7_powQ_pos b (tau * Z.succ (Z.log2 (Z.max 1 (Qnum Kt)))) Hb ltac:(lia)) as [Hpospow].
  assert (Hm2 : (pn7_powQ b (tau * Z.succ (Z.log2 (Z.max 1 (Qnum Kt)))) <
                 pn7_powQ b (tau * Z.succ (Z.log2 (Z.max 1 (Qnum Kt)))) *
                 (c0 * pn7_powQ b (Z.succ (Z.log2 (Z.max 1 (Z.pos (Qden c0)))))))%Q).
  { rewrite <- (Qmult_1_l (pn7_powQ b (tau * Z.succ (Z.log2 (Z.max 1 (Qnum Kt)))))) at 1.
    rewrite (Qmult_comm (pn7_powQ b (tau * Z.succ (Z.log2 (Z.max 1 (Qnum Kt)))))
                        (c0 * pn7_powQ b (Z.succ (Z.log2 (Z.max 1 (Z.pos (Qden c0))))))).
    apply (Qmult_lt_compat_r 1
             (c0 * pn7_powQ b (Z.succ (Z.log2 (Z.max 1 (Z.pos (Qden c0))))))
             (pn7_powQ b (tau * Z.succ (Z.log2 (Z.max 1 (Qnum Kt)))))).
    - exact Hpospow.
    - exact Hlt2. }
  exact (Qle_lt_trans _ _ _ Hmono Hm2).
Defined.


Lemma pn7_qle_add_pos : forall u w : Q, (0 <= w)%Q -> (u <= u + w)%Q.
Proof.
  intros u w Hw.
  rewrite <- (Qplus_0_r u) at 1.
  apply (proj2 (Qplus_le_r 0 w u)). exact Hw.
Defined.

Lemma pn7_qle_lower1 : forall a c : Q, (c <= a + 1)%Q -> (-1 <= a - c)%Q.
Proof.
  intros a c Hc.
  apply (proj1 (Qplus_le_r (-1) (a - c) c)).
  change (c + -1 <= c + (a + -c))%Q.
  rewrite Qplus_assoc.
  rewrite (Qplus_comm c a).
  rewrite <- Qplus_assoc.
  rewrite Qplus_opp_r.
  rewrite Qplus_0_r.
  rewrite <- (Qplus_0_r a).
  rewrite <- (Qplus_opp_r 1).
  rewrite (Qplus_assoc a 1 (-1)).
  apply (proj2 (Qplus_le_l c (a + 1) (-1))). exact Hc.
Defined.

Lemma pn7_qle_lower : forall a c t : Q, (0 <= t)%Q -> (c <= a + 1)%Q ->
  (-1 <= a + t - c)%Q.
Proof.
  intros a c t Ht Hc.
  assert (Hrw : (a + t - c == (a - c) + t)%Q) by ring.
  rewrite Hrw.
  apply (Qle_trans (-1) (a - c) ((a - c) + t)).
  - apply pn7_qle_lower1. exact Hc.
  - apply pn7_qle_add_pos. exact Ht.
Defined.

Lemma pn7_qle_upper1 : forall a c n : Q, (n <= c)%Q -> (a < n + 1)%Q ->
  (a - c <= 1)%Q.
Proof.
  intros a c n Hn Hlt.
  apply (proj1 (Qplus_le_r (a - c) 1 c)).
  change (c + (a + -c) <= c + 1)%Q.
  rewrite Qplus_assoc.
  rewrite (Qplus_comm c a).
  rewrite <- Qplus_assoc.
  rewrite Qplus_opp_r.
  rewrite Qplus_0_r.
  apply (Qle_trans a (n + 1) (c + 1)).
  - exact (Qlt_le_weak _ _ Hlt).
  - apply (proj2 (Qplus_le_l n c 1)). exact Hn.
Defined.

Lemma pn7_qle_upper : forall a c t : Q, (a <= c)%Q -> (t <= 1)%Q ->
  (a + t - c <= 1)%Q.
Proof.
  intros a c t Hac Ht.
  assert (Hrw : (a + t - c == (a - c) + t)%Q) by ring.
  rewrite Hrw.
  assert (Hac0 : (a - c <= 0)%Q).
  { rewrite <- (Qplus_opp_r c). change (a + -c <= c + -c)%Q.
    apply (proj2 (Qplus_le_l a c (-c))). exact Hac. }
  apply (Qle_trans ((a - c) + t) ((a - c) + 1) 1).
  - apply (proj2 (Qplus_le_r t 1 (a - c))). exact Ht.
  - apply (Qle_trans ((a - c) + 1) (0 + 1) 1).
    + apply (proj2 (Qplus_le_l (a - c) 0 1)). exact Hac0.
    + rewrite (Qplus_comm 0 1). rewrite Qplus_0_r. apply Qle_refl.
Defined.


(* ------------------------------------------------------------------------- *)
(* 5. Premise Faces (All Explicit Forall Parameters, No Declaration Face)    *)
(* ------------------------------------------------------------------------- *)

(* Separation premise: q^sigma * dval(p,q)^tau >= c0 for every q >= 1.
   The decision face dval p q carries the q-normalized Q face of the
   linear form |q*x - p|: the bridge premise below ties it to |q*x - p|
   through the factor q, which is the tau-power discretization of the
   irrationality-measure lower bound with exponent sigma/tau. *)
Definition Hyp_sep (sigma tau : Z) (c0 : Q) (dval : Z -> Z -> Q) : Set :=
  forall p q : Z, (1 <= q)%Z ->
    pn7_QleT c0 (Qpower (inject_Z q) sigma * Qpower (dval p q) tau)%Q.

(* Nonnegativity of the decision face (global, satisfiable).  The
   bridge that ties the face to |q*x - p| is disclosed only at the hit
   pair (P, Qh) as an explicit premise of hit_theorem_general: a
   global bridge over all pairs would contradict the separation
   premise at the pair p/q = x and hollow out the leaf. *)
Definition dval_pos_face (dval : Z -> Z -> Q) : Set :=
  forall p q : Z, pn7_QleT 0 (dval p q).

(* ------------------------------------------------------------------------- *)
(* 6. The Unified Hit Theorem                                                *)
(* ------------------------------------------------------------------------- *)

Theorem hit_theorem_general :
  forall (b : Z) (x : Q) (sigma tau : Z) (c0 : Q) (dval : Z -> Z -> Q)
         (M L P Qh : Z) (Kt : Q),
  (2 <= b)%Z ->
  (1 <= tau)%Z ->
  (0 <= sigma)%Z ->
  (0 < c0)%Q ->
  (0 < Kt)%Q ->
  dval_pos_face dval ->
  pn7_QleT (inject_Z Qh * dval P Qh)
           (Qabs (inject_Z Qh * x - inject_Z P)) ->
  Hyp_sep sigma tau c0 dval ->
  (0 <= M)%Z ->
  (0 <= L)%Z ->
  (1 <= Qh)%Z ->
  pn7_QleT (inject_Z Qh) (pn7_powQ b M) ->
  pn7_QleT (Qabs (x - inject_Z P / inject_Z Qh) * pn7_powQ b (M + L)) Kt ->
  pn7_ZltT (L * tau)%Z ((sigma - tau) * M + hit_C b tau c0 Kt)%Z.
Proof.
  intros b x sigma tau c0 dval M L P Qh Kt
    Hb Htau Hsig Hc0 HKt Hdpos Hdlb Hsep HM HL HQ1 HQb Hhit.
  destruct (Z_le_gt_dec ((sigma - tau) * M + hit_C b tau c0 Kt) (L * tau)) as [Hc | Hok].
  - exfalso.
    pose proof (pn7_qle_elim _ _ Hdlb) as HdlbP.
    pose proof (pn7_qle_elim _ _ Hhit) as HhitP.
    pose proof (pn7_qle_elim _ _ (Hsep P Qh HQ1)) as HsepP.
    assert (HQpos : (0 < inject_Z Qh)%Q).
    { destruct (pn7_zlt_Qlt Qh ltac:(lia)) as [Hq]. exact Hq. }
    assert (HQnn : 0 <= inject_Z Qh) by (apply Qlt_le_weak; exact HQpos).
    assert (HBMLpos : (0 < pn7_powQ b (M + L))%Q).
    { destruct (pn7_powQ_pos b (M + L) Hb ltac:(lia)) as [Hq]. exact Hq. }
    assert (HBMLnn : 0 <= pn7_powQ b (M + L)) by (apply Qlt_le_weak; exact HBMLpos).
    assert (HBmnn : 0 <= pn7_powQ b M).
    { pose proof (pn7_powQ_pos b M Hb HM) as Hp. destruct Hp as [Hp].
      exact (Qlt_le_weak 0 _ Hp). }
    assert (Hdvnn : (0 <= dval P Qh)%Q) by (apply pn7_qle_elim; exact (Hdpos P Qh)).
    assert (HEnn : (0 <= Qabs (x - inject_Z P / inject_Z Qh))%Q) by apply Qabs_nonneg.
    assert (Habs_eq : (Qabs (inject_Z Qh * x - inject_Z P) ==
                      inject_Z Qh * Qabs (x - inject_Z P / inject_Z Qh))%Q).
    { assert (Hnz : ~ inject_Z Qh == 0).
      { apply Qnot_eq_sym; apply Qlt_not_eq; exact HQpos. }
      assert (Hring : (inject_Z Qh * (x - inject_Z P / inject_Z Qh) ==
                       inject_Z Qh * x - inject_Z P)%Q)
        by (field; assumption).
      rewrite <- Hring, Qabs_Qmult, (Qabs_pos (inject_Z Qh) HQnn).
      reflexivity. }
    rewrite Habs_eq in HdlbP.
    assert (HdvE : (dval P Qh <= Qabs (x - inject_Z P / inject_Z Qh))%Q).
    { apply (Qmult_lt_0_le_reg_r (dval P Qh)
               (Qabs (x - inject_Z P / inject_Z Qh)) (inject_Z Qh) HQpos).
      rewrite (Qmult_comm (dval P Qh) (inject_Z Qh)),
              (Qmult_comm (Qabs (x - inject_Z P / inject_Z Qh)) (inject_Z Qh)).
      exact HdlbP. }
    (* product bound at the hit point: dval * b^(M+L) <= Kt *)
    assert (Hprod : (dval P Qh * pn7_powQ b (M + L) <= Kt)%Q).
    { apply (Qle_trans _ (Qabs (x - inject_Z P / inject_Z Qh) * pn7_powQ b (M + L))).
      - apply Qmult_le_compat_r; [exact HdvE | exact HBMLnn].
      - exact HhitP. }
    (* tau-power product law and monotone lift *)
    assert (Hpowmult : ( Qpower (dval P Qh * pn7_powQ b (M + L)) tau ==
                       Qpower (dval P Qh) tau * Qpower (pn7_powQ b (M + L)) tau)%Q)
      by (apply Qmult_power).
    assert (HmonoHit : ( Qpower (dval P Qh * pn7_powQ b (M + L)) tau <= Qpower Kt tau)%Q).
    { apply pn7_Qpow_mono.
      - apply Qmult_le_0_compat; [exact Hdvnn | exact HBMLnn].
      - exact Hprod.
      - lia. }
    assert (Hfold : (c0 * Qpower (pn7_powQ b (M + L)) tau <=
                     Qpower (inject_Z Qh) sigma * Qpower Kt tau)%Q).
    { assert (Hm1 : (c0 * Qpower (pn7_powQ b (M + L)) tau <=
                     Qpower (inject_Z Qh) sigma * Qpower (dval P Qh) tau *
                     Qpower (pn7_powQ b (M + L)) tau)%Q).
      { apply Qmult_le_compat_r; [exact HsepP | apply Qpower_0_le; exact HBMLnn]. }
      rewrite <- Qmult_assoc in Hm1.
      rewrite <- Hpowmult in Hm1.
      assert (Hm2 : (Qpower (dval P Qh * pn7_powQ b (M + L)) tau *
                     Qpower (inject_Z Qh) sigma <=
                     Qpower Kt tau * Qpower (inject_Z Qh) sigma)%Q)
        by (apply Qmult_le_compat_r;
              [exact HmonoHit | apply Qpower_0_le; exact HQnn]).
      rewrite (Qmult_comm (Qpower Kt tau) (Qpower (inject_Z Qh) sigma)) in Hm2.
      rewrite (Qmult_comm (Qpower (inject_Z Qh) sigma)
                          (Qpower (dval P Qh * pn7_powQ b (M + L)) tau)) in Hm1.
      exact (Qle_trans _ _ _ Hm1 Hm2). }
    (* denominator lift and integer-exponent collapses *)
    assert (HmonoQh : (Qpower (inject_Z Qh) sigma <= pn7_powQ b (M * sigma))%Q).
    { pose proof (pn7_qle_elim _ _ HQb) as HQbP.
      assert (Hm : (Qpower (inject_Z Qh) sigma <= Qpower (pn7_powQ b M) sigma)%Q)
        by (apply pn7_Qpow_mono; [exact HQnn | exact HQbP | exact Hsig]).
      assert (HcollM := pn7_powQ_collapse b M sigma Hb HM Hsig).
      destruct HcollM as [HcollM].
      rewrite HcollM in Hm. exact Hm. }
    assert (HcollML := pn7_powQ_collapse b (M + L) tau Hb ltac:(lia) ltac:(lia)).
    destruct HcollML as [HcollML].
    rewrite HcollML in Hfold.
    assert (Hcomb2 : (c0 * pn7_powQ b ((M + L) * tau) <=
                      pn7_powQ b (M * sigma) * Qpower Kt tau)%Q).
    { apply (Qle_trans _ (Qpower (inject_Z Qh) sigma * Qpower Kt tau)).
      - exact Hfold.
      - apply Qmult_le_compat_r; [exact HmonoQh | apply Qpower_0_le; exact (Qlt_le_weak 0 Kt HKt)]. }
    (* multiply by b^(L*tau) and fold the exponent sums *)
    assert (HLQpos : (0 < pn7_powQ b (L * tau))%Q).
    { destruct (pn7_powQ_pos b (L * tau) Hb ltac:(lia)) as [Hq]. exact Hq. }
    assert (HaddL : pn7_QeqT (pn7_powQ b ((M + L) * tau + L * tau))
                             (pn7_powQ b ((M + L) * tau) * pn7_powQ b (L * tau))).
    { apply pn7_powQ_add; lia. }
    destruct HaddL as [HaddL].
    assert (HMLt : pn7_QeqT (pn7_powQ b (M * sigma + L * tau))
                            (pn7_powQ b (M * sigma) * pn7_powQ b (L * tau))).
    { apply pn7_powQ_add; lia. }
    destruct HMLt as [HMLt].
    assert (HU1 : (c0 * pn7_powQ b ((M + L) * tau + L * tau) <=
                   pn7_powQ b (M * sigma + L * tau) * Qpower Kt tau)%Q).
    { assert (Hm : (c0 * pn7_powQ b ((M + L) * tau) * pn7_powQ b (L * tau) <=
                    (pn7_powQ b (M * sigma) * Qpower Kt tau) * pn7_powQ b (L * tau))%Q).
      { rewrite (Qmult_comm c0 (pn7_powQ b ((M + L) * tau))).
        apply (Qmult_le_compat_r (pn7_powQ b ((M + L) * tau) * c0)
                                 (pn7_powQ b (M * sigma) * Qpower Kt tau)
                                 (pn7_powQ b (L * tau))).
        - rewrite (Qmult_comm (pn7_powQ b ((M + L) * tau)) c0).
          exact Hcomb2.
        - exact (Qlt_le_weak _ _ HLQpos). }
      rewrite <- (Qmult_assoc c0 (pn7_powQ b ((M + L) * tau))
                    (pn7_powQ b (L * tau))) in Hm.
      rewrite <- (Qmult_assoc (pn7_powQ b (M * sigma)) (Qpower Kt tau)
                    (pn7_powQ b (L * tau))) in Hm.
      rewrite (Qmult_comm (Qpower Kt tau) (pn7_powQ b (L * tau))) in Hm.
      rewrite (Qmult_assoc (pn7_powQ b (M * sigma)) (pn7_powQ b (L * tau))
                    (Qpower Kt tau)) in Hm.
      rewrite <- HaddL in Hm.
      rewrite <- HMLt in Hm.
      exact Hm. }
    (* the constant line: b^C dominates Kt^tau / c0 *)
    assert (Hcert := pn7_hit_C_cert b tau c0 Kt Hb Htau Hc0 HKt).
    assert (HCpos : (0 < pn7_powQ b (hit_C b tau c0 Kt))%Q).
    { destruct (pn7_powQ_pos b (hit_C b tau c0 Kt) Hb (pn7_hit_C_ge0 b tau c0 Kt Htau))
        as [Hq]. exact Hq. }
    (* b^(e2 + C) <= b^e1 from the assumed arithmetic line *)
    assert (Hsumle : ((M * sigma + L * tau) + hit_C b tau c0 Kt <=
                      (M + L) * tau + L * tau)%Z) by lia.
    assert (HU3 : pn7_QleT (pn7_powQ b (M * sigma + L * tau) *
                           pn7_powQ b (hit_C b tau c0 Kt))
                           (pn7_powQ b ((M + L) * tau + L * tau))).
    { apply pn7_QleT_i.
      assert (HaddC : pn7_QeqT (pn7_powQ b ((M * sigma + L * tau) + hit_C b tau c0 Kt))
                               (pn7_powQ b (M * sigma + L * tau) *
                                pn7_powQ b (hit_C b tau c0 Kt))).
      { pose proof (pn7_hit_C_ge0 b tau c0 Kt Htau) as HCge0.
        apply pn7_powQ_add; lia. }
      destruct HaddC as [HaddC].
      rewrite <- HaddC.
      unfold pn7_powQ.
      apply (Qpower_le_compat_l (inject_Z b)).
      - exact Hsumle.
      - apply pn7_zle_raw. lia. }
    destruct HU3 as [HU3].
    (* the closing chain: A <= B <= D < A *)
    assert (HKtnn : (0 <= Qpower Kt tau)%Q) by (apply Qpower_0_le; exact (Qlt_le_weak 0 Kt HKt)).
    assert (HU4 : ((pn7_powQ b (M * sigma + L * tau) * Qpower Kt tau) *
                   pn7_powQ b (hit_C b tau c0 Kt) <=
                   pn7_powQ b ((M + L) * tau + L * tau) * Qpower Kt tau)%Q).
    { rewrite (Qmult_comm (pn7_powQ b (M * sigma + L * tau)) (Qpower Kt tau)).
      rewrite <- (Qmult_assoc (Qpower Kt tau) (pn7_powQ b (M * sigma + L * tau))
                    (pn7_powQ b (hit_C b tau c0 Kt))).
      rewrite (Qmult_comm (Qpower Kt tau)
                    (pn7_powQ b (M * sigma + L * tau) * pn7_powQ b (hit_C b tau c0 Kt))).
      apply (Qmult_le_compat_r (pn7_powQ b (M * sigma + L * tau) *
                                pn7_powQ b (hit_C b tau c0 Kt))
                               (pn7_powQ b ((M + L) * tau + L * tau))
                               (Qpower Kt tau)).
      - exact HU3.
      - exact HKtnn. }
    assert (HU5 : (pn7_powQ b ((M + L) * tau + L * tau) * Qpower Kt tau <
                   c0 * pn7_powQ b (hit_C b tau c0 Kt) *
                   pn7_powQ b ((M + L) * tau + L * tau))%Q).
    { rewrite (Qmult_comm (pn7_powQ b ((M + L) * tau + L * tau)) (Qpower Kt tau)).
      destruct (pn7_powQ_pos b ((M + L) * tau + L * tau) Hb ltac:(lia)) as [HDpos].
      destruct Hcert as [HcertP].
      apply (Qmult_lt_compat_r (Qpower Kt tau)
               (c0 * pn7_powQ b (hit_C b tau c0 Kt))
               (pn7_powQ b ((M + L) * tau + L * tau))).
      - exact HDpos.
      - exact HcertP. }
    assert (HU6 : (pn7_powQ b ((M + L) * tau + L * tau) *
                   (c0 * pn7_powQ b (hit_C b tau c0 Kt)) ==
                   c0 * pn7_powQ b ((M + L) * tau + L * tau) *
                   pn7_powQ b (hit_C b tau c0 Kt))%Q) by ring.
    assert (HU7 : (c0 * pn7_powQ b ((M + L) * tau + L * tau) *
                   pn7_powQ b (hit_C b tau c0 Kt) <=
                   (pn7_powQ b (M * sigma + L * tau) * Qpower Kt tau) *
                   pn7_powQ b (hit_C b tau c0 Kt))%Q).
    { apply Qmult_le_compat_r; [exact HU1 | exact (Qlt_le_weak _ _ HCpos)]. }
    pose proof (Qle_trans _ _ _ HU7 HU4) as HleAB.
    pose proof (Qle_lt_trans _ _ _ HleAB HU5) as HchainB.
    assert (Hfl' : (c0 * pn7_powQ b (hit_C b tau c0 Kt) * pn7_powQ b ((M + L) * tau + L * tau) ==
                    c0 * pn7_powQ b ((M + L) * tau + L * tau) * pn7_powQ b (hit_C b tau c0 Kt))%Q) by ring.
    rewrite Hfl' in HchainB.
    exact (Qlt_irrefl _ HchainB).
  - apply pn7_ZltT_i. lia.
Defined.

(* ------------------------------------------------------------------------- *)
(* 7. Structure Instances (One-Step Instantiations)                          *)
(* ------------------------------------------------------------------------- *)

(* 7a. Zero-run instance.  Positions M+1..M+L of x are all zero after
   the A-prefix, registered as 0 <= b^M * x - A < b^-L in positive
   powers.  The approximand is the truncation A / b^M with denominator
   b^M and tail constant b/(b-1).  A mid-stream run never reduces the
   denominator: the face stays Q <= b^M and no b^(M-L) step occurs. *)
Definition pn7_tail_const (b : Z) : Q := inject_Z b / inject_Z (b - 1)%Z.

Lemma pn7_tail_const_pos : forall b : Z, (2 <= b)%Z -> pn7_QltT 0 (pn7_tail_const b).
Proof.
  intros b Hb. unfold pn7_tail_const. apply pn7_QltT_i.
  apply (Qmult_lt_0_compat (inject_Z b) (/ inject_Z (b - 1)%Z)).
  - apply pn7_zlt_raw. lia.
  - apply Qinv_lt_0_compat. apply pn7_zlt_raw. lia.
Defined.

Lemma pn7_tail_const_ge1 : forall b : Z, (2 <= b)%Z -> (1 <= pn7_tail_const b)%Q.
Proof.
  intros b Hb. unfold pn7_tail_const.
  apply (Qle_shift_div_l 1 (inject_Z b) (inject_Z (b - 1)%Z)).
  - apply pn7_zlt_raw. lia.
  - rewrite Qmult_1_l. apply pn7_zle_Qle. lia.
Defined.

Lemma pn7_run_ge1 : forall (b M : Z), (2 <= b)%Z -> (1 <= M)%Z -> (1 <= b ^ M)%Z.
Proof.
  intros b M Hb HM.
  assert (H : (0 < b ^ M)%Z) by (apply Z.pow_pos_nonneg; lia). lia.
Defined.

Theorem run_instance :
  forall (b : Z) (x : Q) (sigma tau : Z) (c0 : Q) (dval : Z -> Z -> Q)
         (M L A : Z),
  (2 <= b)%Z ->
  (1 <= tau)%Z ->
  (0 <= sigma)%Z ->
  (0 < c0)%Q ->
  dval_pos_face dval ->
  Hyp_sep sigma tau c0 dval ->
  (1 <= M)%Z ->
  (1 <= L)%Z ->
  pn7_QleT 0 (pn7_powQ b M * x - inject_Z A) ->
  pn7_QltT ((pn7_powQ b M * x - inject_Z A) * pn7_powQ b L) 1 ->
  pn7_QleT (inject_Z (Z.pow b M) * dval A (Z.pow b M))
           (Qabs (inject_Z (Z.pow b M) * x - inject_Z A)) ->
  pn7_ZltT (L * tau)%Z ((sigma - tau) * M + hit_C b tau c0 (pn7_tail_const b))%Z.
Proof.
  intros b x sigma tau c0 dval M L A
    Hb Htau Hsig Hc0 Hdpos Hsep HM HL Hlo Hhi Hbr.
  assert (Hi : pn7_powQ b M == inject_Z (b ^ M)%Z)
    by (apply pn7_qeq_elim; apply pn7_powQ_inject; lia).
  assert (HQt : (1 <= Z.pow b M)%Z) by (apply pn7_run_ge1; assumption).
  assert (HQb : pn7_QleT (inject_Z (Z.pow b M)) (pn7_powQ b M)).
  { apply pn7_QleT_i. rewrite Hi. apply pn7_zle_Qle. lia. }
  assert (HKt : pn7_QltT 0 (pn7_tail_const b)) by (apply pn7_tail_const_pos; exact Hb).
  (* the hit face: |x - A/b^M| * b^(M+L) <= b/(b-1) *)
  assert (Hhit : pn7_QleT (Qabs (x - inject_Z A / inject_Z (Z.pow b M)) *
                           pn7_powQ b (M + L)) (pn7_tail_const b)).
  { apply pn7_QleT_i.
    assert (Hs : pn7_QeqT (pn7_powQ b (M + L)) (pn7_powQ b M * pn7_powQ b L))
      by (apply pn7_powQ_add; lia).
    destruct Hs as [Hs].
    pose proof (pn7_qle_elim _ _ Hlo) as HloP.
    pose proof (pn7_qlt_elim _ _ Hhi) as HhiP.
    assert (Had : ( Qabs (pn7_powQ b M * x - inject_Z A) ==
                  pn7_powQ b M * Qabs (x - inject_Z A / pn7_powQ b M))%Q).
    { assert (HnzM : ~ pn7_powQ b M == 0).
      { apply Qnot_eq_sym. apply Qlt_not_eq.
        rewrite Hi.
        destruct (pn7_zlt_Qlt (b ^ M) ltac:(lia)) as [Hq]. exact Hq. }
      assert (Hring : ( pn7_powQ b M * (x - inject_Z A / pn7_powQ b M) ==
                      pn7_powQ b M * x - inject_Z A)%Q).
      { rewrite <- (pn7_zdivq_mul A (pn7_powQ b M) HnzM) at 2.
        generalize (pn7_powQ b M) x (inject_Z A / pn7_powQ b M). clear.
        intros u v d. ring. }
      assert (Hnn : 0 <= pn7_powQ b M).
      { rewrite Hi. apply Qlt_le_weak.
        destruct (pn7_zlt_Qlt (b ^ M) ltac:(lia)) as [Hq]. exact Hq. }
      rewrite <- Hring, Qabs_Qmult, (Qabs_pos (pn7_powQ b M) Hnn). reflexivity. }
    assert (Had' : ( Qabs (pn7_powQ b M * x - inject_Z A) ==
                   pn7_powQ b M * x - inject_Z A)%Q) by (apply Qabs_pos; exact HloP).
    assert (Habsmove : ( Qabs (pn7_powQ b M * x - inject_Z A) * pn7_powQ b L ==
                       Qabs (x - inject_Z A / pn7_powQ b M) *
                       (pn7_powQ b M * pn7_powQ b L))%Q).
    { rewrite Had.
      rewrite (Qmult_comm (pn7_powQ b M) (Qabs (x - inject_Z A / pn7_powQ b M))).
      rewrite Qmult_assoc. reflexivity. }
    rewrite Hs, <- Hi, <- Habsmove, Had'.
    apply (Qle_trans _ 1).
    - exact (Qlt_le_weak _ _ HhiP).
    - apply pn7_tail_const_ge1. exact Hb. }
  apply pn7_ZltT_i.
  destruct (Z_le_gt_dec ((sigma - tau) * M + hit_C b tau c0 (pn7_tail_const b)) (L * tau))
    as [Hbad | Hok].
  - exfalso.
    destruct HKt as [HKtP].
    assert (HM0 : (0 <= M)%Z) by lia.
    assert (HL0 : (0 <= L)%Z) by lia.
    destruct (hit_theorem_general b x sigma tau c0 dval M L A (Z.pow b M) (pn7_tail_const b)
             Hb Htau Hsig Hc0 HKtP Hdpos Hbr Hsep HM0 HL0 HQt HQb Hhit) as [Hcon].
    lia.
  - apply pn7_ZltT_i. lia.
Defined.

(* 7b. Near-period instance.  A length-L block of value W repeats K
   times at positions M+1..M+LK, with prefix N = A*b^(LK) + W*S,
   S = 1 + b^L + ... + b^(L*(K-1)) the block-repetition sum certified
   by pn7_block_sum_spec ((b^L-1)*S = b^(LK)-1).  The near-period
   approximand Pper/Qper carries the b^(LK)-1-form denominator
   (b^L-1)*b^M <= b^(M+L), and both x and the approximand share the
   window [N, N+1) at scale b^(M+LK): the same-form upper bound lands
   on L*(K-1). *)
Section ZSumScope.
Local Open Scope Z_scope.
Fixpoint pn7_gsum (u : Z) (k : nat) : Z :=
  match k with
  | O => 0
  | S k' => pn7_gsum u k' + (u ^ Z.of_nat k')%Z
  end.

Lemma pn7_gsum_spec : forall (u : Z) (k : nat), (1 <= u)%Z ->
  (u - 1) * pn7_gsum u k = (u ^ Z.of_nat k)%Z - 1.
Proof.
  intros u k Hu.
  induction k as [| k' IH].
  - cbn [pn7_gsum Z.of_nat]. rewrite Z.pow_0_r, Z.mul_0_r. reflexivity.
  - cbn [pn7_gsum]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    rewrite Z.mul_add_distr_l, IH. ring.
Defined.

Definition pn7_block_sum (b L K : Z) : Z := pn7_gsum (Z.pow b L) (Z.to_nat (Z.max 0 K)).

Lemma pn7_block_sum_spec : forall (b L K : Z), (2 <= b)%Z -> (1 <= L)%Z -> (1 <= K)%Z ->
  ((b ^ L - 1) * pn7_block_sum b L K = b ^ (L * K) - 1)%Z.
Proof.
  intros b L K Hb HL HK. unfold pn7_block_sum.
  rewrite Z.max_r by lia.
  assert (Hu : (1 <= b ^ L)%Z)
    by (pose proof (Z.pow_pos_nonneg b L ltac:(lia) ltac:(lia)) as Hp; lia).
  pose proof (pn7_gsum_spec (b ^ L)%Z (Z.to_nat K) Hu) as Hs.
  assert (He : Z.of_nat (Z.to_nat K) = K) by (apply Z2Nat.id; lia).
  rewrite He in Hs.
  assert (Hpow : (b ^ L) ^ K = b ^ (L * K)%Z).
  { rewrite <- Z.pow_mul_r by lia. reflexivity. }
  rewrite Hpow in Hs. exact Hs.
Defined.
End ZSumScope.

Lemma pn7_period_ge1 : forall (b M L : Z), (2 <= b)%Z -> (0 <= M)%Z -> (1 <= L)%Z ->
  (1 <= (b ^ L - 1) * b ^ M)%Z.
Proof.
  intros b M L Hb HM HL.
  assert (HA : (2 <= b ^ L)%Z).
  { pose proof (Z.pow_gt_lin_r b L ltac:(lia) ltac:(lia)) as Hp. lia. }
  assert (HB : (1 <= b ^ M)%Z).
  { pose proof (Z.pow_pos_nonneg b M ltac:(lia) ltac:(lia)) as Hp. lia. }
  exact (Z.mul_le_mono_nonneg 1 (b ^ L - 1) 1 (b ^ M)
           ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
Defined.

Lemma pn7_period_den_le : forall (b M L : Z), (2 <= b)%Z -> (0 <= M)%Z -> (1 <= L)%Z ->
  ((b ^ L - 1) * b ^ M <= b ^ (M + L) * 1)%Z.
Proof.
  intros b M L Hb HM HL.
  assert (H1 : (b ^ (M + L) = b ^ M * b ^ L)%Z) by (rewrite Z.pow_add_r; lia).
  assert (H2 : (b ^ M <= b ^ M * b ^ L)%Z).
  { assert (H3 : (1 <= b ^ L)%Z)
      by (pose proof (Z.pow_pos_nonneg b L ltac:(lia) ltac:(lia)) as Hp; lia).
    assert (H4 : (0 <= b ^ M)%Z) by (apply Z.pow_nonneg; lia).
    rewrite <- (Z.mul_1_r (b ^ M)) at 1.
    apply Z.mul_le_mono_nonneg_l; lia. }
  rewrite H1. lia.
Defined.

Theorem period_instance :
  forall (b : Z) (x : Q) (sigma tau : Z) (c0 : Q) (dval : Z -> Z -> Q)
         (M L K A W N Pper Qper : Z),
  (2 <= b)%Z ->
  (1 <= tau)%Z ->
  (0 <= sigma)%Z ->
  (0 < c0)%Q ->
  dval_pos_face dval ->
  Hyp_sep sigma tau c0 dval ->
  (0 <= M)%Z ->
  (1 <= L)%Z ->
  (1 <= K)%Z ->
  (0 <= W)%Z ->
  pn7_ZeqT N (A * Z.pow b (L * K) + W * pn7_block_sum b L K) ->
  pn7_ZeqT Qper ((Z.pow b L - 1) * Z.pow b M) ->
  pn7_ZeqT Pper (A * (Z.pow b L - 1) + W) ->
  pn7_QleT (inject_Z N) (pn7_powQ b (M + L * K) * x) ->
  pn7_QltT (pn7_powQ b (M + L * K) * x) (inject_Z (N + 1)) ->
  pn7_QleT (inject_Z N) (inject_Z Pper / inject_Z Qper * pn7_powQ b (M + L * K)) ->
  pn7_QleT (inject_Z Pper / inject_Z Qper * pn7_powQ b (M + L * K)) (inject_Z (N + 1)) ->
  pn7_QleT (inject_Z Qper * dval Pper Qper)
           (Qabs (inject_Z Qper * x - inject_Z Pper)) ->
  pn7_ZltT (L * (K - 1) * tau)%Z ((sigma - tau) * (M + L) + hit_C b tau c0 1)%Z.
Proof.
  intros b x sigma tau c0 dval M L K A W N Pper Qper
    Hb Htau Hsig Hc0 Hdpos Hsep HM HL HK HW0 HN HQper HPper Hxlo Hxhi Hflo Hfhi Hbr.
  assert (HQper1 : (1 <= Qper)%Z).
  { pose proof (pn7_zeq_elim _ _ HQper) as Hq. rewrite Hq.
    apply pn7_period_ge1; assumption. }
  assert (HQb : pn7_QleT (inject_Z Qper) (pn7_powQ b (M + L))).
  { apply pn7_QleT_i.
    assert (HiMh : pn7_powQ b (M + L) == inject_Z (b ^ (M + L))%Z)
      by (apply pn7_qeq_elim; apply pn7_powQ_inject; lia).
    rewrite HiMh. apply pn7_zle_Qle.
    pose proof (pn7_zeq_elim _ _ HQper) as Hq. rewrite Hq.
    pose proof (pn7_period_den_le b M L Hb HM HL) as Hd. lia. }
  assert (HKt : pn7_QltT 0 1) by (apply pn7_QltT_i; exact (pn7_zlt_raw 1%Z ltac:(lia))).
  (* the hit face: |x - F| * b^(M+LK) <= 1, from the two windows *)
  assert (Hhit : pn7_QleT (Qabs (x - inject_Z Pper / inject_Z Qper) *
                           pn7_powQ b (M + L * K)) 1).
  { apply pn7_QleT_i.
    pose proof (pn7_qle_elim _ _ Hxlo) as HxloP.
    pose proof (pn7_qlt_elim _ _ Hxhi) as HxhiP.
    pose proof (pn7_qle_elim _ _ Hflo) as HfloP.
    pose proof (pn7_qle_elim _ _ Hfhi) as HfhiP.
    assert (Habsmove : ( Qabs (pn7_powQ b (M + L * K) * x -
                             inject_Z Pper / inject_Z Qper * pn7_powQ b (M + L * K)) ==
                       Qabs (x - inject_Z Pper / inject_Z Qper) *
                       pn7_powQ b (M + L * K))%Q).
    { assert (Hring : ( pn7_powQ b (M + L * K) * x -
                      inject_Z Pper / inject_Z Qper * pn7_powQ b (M + L * K) ==
                      pn7_powQ b (M + L * K) *
                      (x - inject_Z Pper / inject_Z Qper))%Q).
      { generalize (pn7_powQ b (M + L * K)) x (inject_Z Pper / inject_Z Qper). clear.
        intros u v w. ring. }
      rewrite Hring, Qabs_Qmult.
      assert (Hnn : 0 <= pn7_powQ b (M + L * K)).
      { destruct (pn7_powQ_pos b (M + L * K) Hb ltac:(lia)) as [Hq].
        exact (Qlt_le_weak 0 _ Hq). }
      rewrite (Qabs_pos (pn7_powQ b (M + L * K)) Hnn).
      rewrite (Qmult_comm (pn7_powQ b (M + L * K))
                          (Qabs (x - inject_Z Pper / inject_Z Qper))).
      reflexivity. }
    rewrite <- Habsmove.
    assert (Hlow : (-1 <= pn7_powQ b (M + L * K) * x -
                    inject_Z Pper / inject_Z Qper * pn7_powQ b (M + L * K))%Q).
    { assert (Hcc : (inject_Z Pper / inject_Z Qper * pn7_powQ b (M + L * K) <=
                     pn7_powQ b (M + L * K) * x + 1)%Q).
      { rewrite inject_Z_plus in HfhiP.
        apply (Qle_trans _ (inject_Z N + 1)).
        - exact HfhiP.
        - apply (proj2 (Qplus_le_l (inject_Z N)
                     (pn7_powQ b (M + L * K) * x) 1)). exact HxloP. }
      apply pn7_qle_lower1. exact Hcc. }
    assert (Hhigh : (pn7_powQ b (M + L * K) * x -
                     inject_Z Pper / inject_Z Qper * pn7_powQ b (M + L * K) <= 1)%Q).
    { rewrite inject_Z_plus in HxhiP.
      apply (pn7_qle_upper1 _ _ (inject_Z N)); [exact HfloP | exact HxhiP]. }
    apply (proj2 (Qabs_Qle_condition _ 1)). split; [exact Hlow | exact Hhigh]. }
  apply pn7_ZltT_i.
  destruct (Z_le_gt_dec ((sigma - tau) * (M + L) + hit_C b tau c0 1)
                           (L * (K - 1) * tau)) as [Hbad | Hok].
  - exfalso.
    assert (HMh : (0 <= M + L)%Z) by lia.
    assert (HLh : (0 <= L * (K - 1))%Z)
      by exact (Z.mul_le_mono_nonneg_r 0 L (K - 1) ltac:(lia) ltac:(lia)).
    assert (Hsc : ((M + L) + L * (K - 1) = M + L * K)%Z)
      by (rewrite Z.mul_sub_distr_l, Z.mul_1_r; lia).
    rewrite <- Hsc in Hhit.
    destruct (hit_theorem_general b x sigma tau c0 dval (M + L) (L * (K - 1)) Pper Qper 1
               Hb Htau Hsig Hc0 (pn7_zlt_raw 1%Z ltac:(lia)) Hdpos Hbr Hsep HMh HLh HQper1 HQb Hhit)
      as [Hcon].
    lia.
  - apply pn7_ZltT_i. lia.
Defined.

(* 7c. Self-copy instance.  The digits at positions M+1..M+L copy the
   first L digits of the M-digit prefix A (high part Hi, low part Lo,
   A = Hi*b^(M-L) + Lo): the approximand is the pure self-period value
   A / (b^M - 1) with denominator b^M - 1 <= b^M, and x and the
   approximand share the window [A*b^L + Hi, A*b^L + Hi + 1) at scale
   b^(M+L): the same-form upper bound lands on L. *)
Lemma pn7_selfcopy_ge1 : forall (b M : Z), (2 <= b)%Z -> (1 <= M)%Z ->
  (1 <= b ^ M - 1)%Z.
Proof.
  intros b M Hb HM.
  assert (H : (2 <= b ^ M)%Z)
    by (pose proof (Z.pow_gt_lin_r b M ltac:(lia) ltac:(lia)) as Hp; lia).
  lia.
Defined.

Lemma pn7_selfcopy_den_le : forall (b M : Z), (2 <= b)%Z -> (1 <= M)%Z ->
  (b ^ M - 1 <= b ^ M * 1)%Z.
Proof.
  intros b M Hb HM.
  assert (H : (1 <= b ^ M)%Z)
    by (pose proof (Z.pow_pos_nonneg b M ltac:(lia) ltac:(lia)) as Hp; lia).
  lia.
Defined.

Theorem selfcopy_instance :
  forall (b : Z) (x : Q) (sigma tau : Z) (c0 : Q) (dval : Z -> Z -> Q)
         (M L A Hi Lo : Z),
  (2 <= b)%Z ->
  (1 <= tau)%Z ->
  (0 <= sigma)%Z ->
  (0 < c0)%Q ->
  dval_pos_face dval ->
  Hyp_sep sigma tau c0 dval ->
  (1 <= L)%Z ->
  (L <= M)%Z ->
  pn7_ZeqT A (Hi * Z.pow b (M - L) + Lo) ->
  (0 <= Hi)%Z ->
  pn7_QleT (inject_Z Hi) (pn7_powQ b L - 1) ->
  (0 <= Lo)%Z ->
  pn7_ZltT Lo (Z.pow b (M - L)) ->
  pn7_and2 (pn7_QleT (inject_Z A) (pn7_powQ b M * x))
           (pn7_QltT (pn7_powQ b M * x) (inject_Z (A + 1))) ->
  pn7_and2 (pn7_QleT (inject_Z (A * Z.pow b L + Hi)) (pn7_powQ b (M + L) * x))
           (pn7_QltT (pn7_powQ b (M + L) * x)
                     (inject_Z (A * Z.pow b L + Hi + 1))) ->
  pn7_QleT (inject_Z (Z.pow b M - 1) * dval A ((Z.pow b M - 1))%Z)
           (Qabs (inject_Z (Z.pow b M - 1) * x - inject_Z A)) ->
  pn7_ZltT (L * tau)%Z ((sigma - tau) * M + hit_C b tau c0 1)%Z.
Proof.
  intros b x sigma tau c0 dval M L A Hi Lo
    Hb Htau Hsig Hc0 Hdpos Hsep HL1 HLM Hdec Hhi0 Hhib Hlo0 Hlob Hprefix Hcopy Hbr.
  assert (HiM : pn7_powQ b M == inject_Z (b ^ M)%Z)
    by (apply pn7_qeq_elim; apply pn7_powQ_inject; lia).
  assert (HiML : pn7_powQ b (M + L) == inject_Z (b ^ (M + L))%Z)
    by (apply pn7_qeq_elim; apply pn7_powQ_inject; lia).
  assert (HiL : pn7_powQ b L == inject_Z (b ^ L)%Z)
    by (apply pn7_qeq_elim; apply pn7_powQ_inject; lia).
  assert (HQs1 : (1 <= Z.pow b M - 1)%Z) by (apply pn7_selfcopy_ge1; [exact Hb | lia]).
  assert (HQs : pn7_QleT (inject_Z (Z.pow b M - 1)) (pn7_powQ b M)).
  { apply pn7_QleT_i. rewrite HiM. apply pn7_zle_Qle.
    pose proof (pn7_selfcopy_den_le b M Hb ltac:(lia)) as Hd. lia. }
  assert (HKt : pn7_QltT 0 1) by (apply pn7_QltT_i; exact (pn7_zlt_raw 1%Z ltac:(lia))).
  pose proof (pn7_zeq_elim _ _ Hdec) as HdecZ.
  assert (Hbm1pos : (0 < b ^ M - 1)%Z) by lia.
  (* the high-part bound Hi <= b^L - 1, as a Z fact *)
  assert (HhiZ : (Hi <= b ^ L - 1)%Z).
  { destruct (Z_le_gt_dec Hi (b ^ L - 1)) as [Hle | Hgt].
    - exact Hle.
    - exfalso.
      pose proof (pn7_qle_elim _ _ Hhib) as Hhibp.
      rewrite HiL in Hhibp.
      assert (Hltq : (inject_Z (b ^ L - 1) < inject_Z Hi)%Q)
        by (apply pn7_inject_lt; lia).
      pose proof (pn7_qeq_elim _ _ (pn7_inject_sub1 (b ^ L))) as Hsub1.
      rewrite <- Hsub1 in Hhibp.
      exact (Qlt_not_eq (inject_Z (b ^ L - 1)) (inject_Z (b ^ L - 1))
               (Qlt_le_trans _ _ _ Hltq Hhibp) eq_refl). }
  (* the window remainder Lo*b^L + Hi lies in [0, b^M - 1] *)
  assert (Htheta0 : (0 <= Lo * b ^ L + Hi)%Z).
  { pose proof (Z.mul_le_mono_nonneg_r 0 Lo (b ^ L) ltac:(lia) ltac:(lia)) as Hp. lia. }
  assert (HblM : (b ^ L * b ^ (M - L) = b ^ M)%Z)
    by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  assert (Htheta1 : (Lo * b ^ L + Hi <= b ^ M - 1)%Z).
  { assert (HbL0 : (0 <= b ^ L)%Z) by (apply Z.pow_nonneg; lia).
    pose proof (pn7_zlt_elim _ _ Hlob) as HlobZ.
    assert (Hprod : (Lo * b ^ L <= (b ^ (M - L) - 1) * b ^ L)%Z).
    { apply Z.mul_le_mono_nonneg_r; [exact HbL0 | lia]. }
    assert (HbmL : (b ^ (M - L) * b ^ L = b ^ M)%Z)
      by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
    assert (Hsplit : ((b ^ (M - L) - 1) * b ^ L = b ^ (M - L) * b ^ L - b ^ L)%Z) by ring.
    lia. }
  destruct (pn7_and2_elims _ _ Hcopy) as [Hc1 Hc2].
  destruct (pn7_and2_elims _ _ Hprefix) as [Hp1 Hp2].
  pose proof (pn7_qle_elim _ _ Hp1) as Hp1P.
  pose proof (pn7_qlt_elim _ _ Hp2) as Hp2P.
  pose proof (pn7_qle_elim _ _ Hc1) as Hc1P.
  pose proof (pn7_qlt_elim _ _ Hc2) as Hc2P.
  rewrite HiML in Hc1P, Hc2P.
  assert (Hnz : ~ inject_Z (b ^ M - 1)%Z == 0).
  { apply Qnot_eq_sym. apply Qlt_not_eq.
    destruct (pn7_zlt_Qlt (b ^ M - 1) Hbm1pos) as [Hq]. exact Hq. }
  (* the self-period value sits in the copied window at scale b^(M+L) *)
  assert (Hzid : (A * b ^ (M + L) =
                  (A * b ^ L + Hi) * (b ^ M - 1) + (Lo * b ^ L + Hi))%Z).
  { assert (Hw1 : (b ^ (M - L) * b ^ L = b ^ M)%Z)
      by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
    assert (Hw2 : (b ^ (M - L) * b ^ (M + L) = b ^ M * b ^ M)%Z)
      by (rewrite <- !Z.pow_add_r by lia; f_equal; lia).
    assert (Hw3 : (b ^ L * b ^ M = b ^ (M + L))%Z)
      by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
    rewrite HdecZ.
    assert (Hl : ((Hi * b ^ (M - L) + Lo) * b ^ (M + L) =
                  Hi * (b ^ (M - L) * b ^ (M + L)) + Lo * b ^ (M + L))%Z) by ring.
    assert (Hr : (((Hi * b ^ (M - L) + Lo) * b ^ L + Hi) * (b ^ M - 1) +
                  (Lo * b ^ L + Hi) =
                  Hi * (b ^ (M - L) * b ^ L) * b ^ M + Lo * (b ^ L * b ^ M) +
                  Hi * b ^ M - (Hi * (b ^ (M - L) * b ^ L) + Lo * b ^ L + Hi) +
                  (Lo * b ^ L + Hi))%Z) by ring.
    rewrite Hl, Hr, Hw2, Hw1, Hw3.
    lia. }
  assert (Hbid : ( inject_Z A * inject_Z (b ^ (M + L)) ==
                 inject_Z (A * b ^ L + Hi) * inject_Z (b ^ M - 1) +
                 inject_Z (Lo * b ^ L + Hi))%Q).
  { rewrite <- !inject_Z_mult, <- inject_Z_plus.
    rewrite Hzid. reflexivity. }
  assert (HFB : ( inject_Z A / inject_Z (b ^ M - 1)%Z * inject_Z (b ^ (M + L)) ==
                inject_Z (A * b ^ L + Hi) +
                inject_Z (Lo * b ^ L + Hi) / inject_Z (b ^ M - 1)%Z)%Q).
  { apply (proj1 (Qmult_inj_l (inject_Z A / inject_Z (b ^ M - 1)%Z *
                               inject_Z (b ^ (M + L)))
                              (inject_Z (A * b ^ L + Hi) +
                               inject_Z (Lo * b ^ L + Hi) / inject_Z (b ^ M - 1)%Z)
                              (inject_Z (b ^ M - 1)%Z) Hnz)).
    rewrite (Qmult_comm (inject_Z (b ^ M - 1)%Z)
                        (inject_Z A / inject_Z (b ^ M - 1)%Z * inject_Z (b ^ (M + L)))).
    rewrite <- (Qmult_assoc (inject_Z A / inject_Z (b ^ M - 1)%Z)
                           (inject_Z (b ^ (M + L))) (inject_Z (b ^ M - 1)%Z)).
    rewrite (Qmult_comm (inject_Z (b ^ (M + L))) (inject_Z (b ^ M - 1)%Z)).
    rewrite Qmult_assoc.
    rewrite (pn7_zdivq_mul A (inject_Z (b ^ M - 1)%Z) Hnz).
    assert (Hrs : ( (inject_Z (b ^ M - 1)%Z *
                   (inject_Z (A * b ^ L + Hi) +
                    inject_Z (Lo * b ^ L + Hi) / inject_Z (b ^ M - 1)%Z)) ==
                  (inject_Z (A * b ^ L + Hi) * inject_Z (b ^ M - 1) +
                   inject_Z (Lo * b ^ L + Hi) / inject_Z (b ^ M - 1)%Z *
                   inject_Z (b ^ M - 1)%Z))%Q) by ring.
    rewrite Hrs.
    rewrite (Qmult_comm (inject_Z (Lo * b ^ L + Hi) / inject_Z (b ^ M - 1)%Z)
                        (inject_Z (b ^ M - 1)%Z)).
    rewrite (Qmult_div_r (inject_Z (Lo * b ^ L + Hi)) (inject_Z (b ^ M - 1)%Z) Hnz).
    rewrite Hbid. reflexivity. }
  assert (Hth0 : (0 <= inject_Z (Lo * b ^ L + Hi) / inject_Z (b ^ M - 1)%Z)%Q).
  { unfold Qdiv. apply Qmult_le_0_compat.
    - exact (pn7_qle_elim _ _ (pn7_zle_Qle 0 (Lo * b ^ L + Hi) Htheta0)).
    - apply Qinv_le_0_compat.
      apply (Qlt_le_weak 0 (inject_Z (b ^ M - 1))).
      destruct (pn7_zlt_Qlt (b ^ M - 1) Hbm1pos) as [Hq]. exact Hq. }
  assert (Hth1 : (inject_Z (Lo * b ^ L + Hi) / inject_Z (b ^ M - 1)%Z <= 1)%Q).
  { apply (Qle_shift_div_r (inject_Z (Lo * b ^ L + Hi)) (inject_Z (b ^ M - 1)%Z) 1).
    - destruct (pn7_zlt_Qlt (b ^ M - 1) Hbm1pos) as [Hq]. exact Hq.
    - rewrite Qmult_1_l. apply pn7_zle_Qle. lia. }
  assert (Hhit : pn7_QleT (Qabs (x - inject_Z A / inject_Z (Z.pow b M - 1)) *
                           pn7_powQ b (M + L)) 1).
  { apply pn7_QleT_i.
    rewrite HiML.
    rewrite (Qabs_Qminus x (inject_Z A / inject_Z (Z.pow b M - 1))).
    assert (Habsmove : ( Qabs (inject_Z A / inject_Z (Z.pow b M - 1) * inject_Z (b ^ (M + L)) -
                             x * inject_Z (b ^ (M + L))) ==
                       Qabs (inject_Z A / inject_Z (Z.pow b M - 1) - x) *
                       inject_Z (b ^ (M + L)))%Q).
    { assert (Hring : ( inject_Z A / inject_Z (Z.pow b M - 1) * inject_Z (b ^ (M + L)) -
                      x * inject_Z (b ^ (M + L)) ==
                      inject_Z (b ^ (M + L)) *
                      (inject_Z A / inject_Z (Z.pow b M - 1) - x))%Q).
      { generalize (inject_Z (b ^ (M + L))) (inject_Z A / inject_Z (Z.pow b M - 1)) x. clear.
        intros u v w. ring. }
      rewrite Hring, Qabs_Qmult.
      assert (Hnn : 0 <= inject_Z (b ^ (M + L))).
      { pose proof (Z.pow_pos_nonneg b (M + L) ltac:(lia) ltac:(lia)) as Hp.
        destruct (pn7_zlt_Qlt (b ^ (M + L)) Hp) as [Hq]. exact (Qlt_le_weak 0 _ Hq). }
      rewrite (Qabs_pos (inject_Z (b ^ (M + L))) Hnn).
      rewrite (Qmult_comm (inject_Z (b ^ (M + L)))
                          (Qabs (inject_Z A / inject_Z (Z.pow b M - 1) - x))).
      reflexivity. }
    rewrite <- Habsmove, HFB.
    assert (Hlow : (-1 <= inject_Z (A * b ^ L + Hi) +
                    inject_Z (Lo * b ^ L + Hi) / inject_Z (b ^ M - 1)%Z -
                    x * inject_Z (b ^ (M + L)))%Q).
    { destruct (pn7_and2_elims _ _ Hcopy) as [Hd1 Hd2].
      pose proof (pn7_qle_elim _ _ Hd1) as Hcl1.
      pose proof (pn7_qlt_elim _ _ Hd2) as Hcl2.
      rewrite HiML in Hcl1, Hcl2.
      rewrite (Qmult_comm (inject_Z (b ^ (M + L))) x) in Hcl1, Hcl2.
      assert (Hclb : (x * inject_Z (b ^ (M + L)) <=
                      inject_Z (A * b ^ L + Hi) + 1)%Q).
      { rewrite inject_Z_plus in Hcl2. apply (Qlt_le_weak _ _ Hcl2). }
      apply pn7_qle_lower; [exact Hth0 | exact Hclb]. }
    assert (Hhigh : (inject_Z (A * b ^ L + Hi) +
                     inject_Z (Lo * b ^ L + Hi) / inject_Z (b ^ M - 1)%Z -
                     x * inject_Z (b ^ (M + L)) <= 1)%Q).
    { destruct (pn7_and2_elims _ _ Hcopy) as [Hcp _].
      pose proof (pn7_qle_elim _ _ Hcp) as Hch1.
      rewrite HiML in Hch1.
      rewrite (Qmult_comm (inject_Z (b ^ (M + L))) x) in Hch1.
      apply pn7_qle_upper; [exact Hch1 | exact Hth1]. }
    apply (proj2 (Qabs_Qle_condition _ 1)). split; [exact Hlow | exact Hhigh]. }
  apply pn7_ZltT_i.
  destruct (Z_le_gt_dec ((sigma - tau) * M + hit_C b tau c0 1) (L * tau)) as [Hbad | Hok].
  - exfalso.
    assert (HM0 : (0 <= M)%Z) by lia.
    assert (HL0 : (0 <= L)%Z) by lia.
    destruct (hit_theorem_general b x sigma tau c0 dval M L A (Z.pow b M - 1) 1
               Hb Htau Hsig Hc0 (pn7_zlt_raw 1%Z ltac:(lia)) Hdpos Hbr Hsep HM0 HL0 HQs1 HQs Hhit)
      as [Hcon].
    lia.
  - apply pn7_ZltT_i. lia.
Defined.

(* ------------------------------------------------------------------------- *)
(* 8. The Vacuum-Band Map Face (Q Layer, Contrast Face)                      *)
(* ------------------------------------------------------------------------- *)

(* Registration: between the two lines lies the current cognition
   vacuum band.  Only the prohibition line is a theorem of this leaf
   (through hit_theorem_general and the three instances); the
   prediction line log_b M is an annotation and carries no theorem. *)
Definition pn7_forbid_line (sigma tau C M : Z) : Q :=
  inject_Z ((sigma - tau) * M + C)%Z.

Definition pn7_predict_ref (b M : Z) : Q :=
  inject_Z (Z.log2 (Z.max 1 M) - Z.log2 (Z.max 1 b))%Z.

Definition vacuum_map_face (sigma tau C b M : Z) : Q * Q :=
  (pn7_forbid_line sigma tau C M, pn7_predict_ref b M).

Theorem pn7_face_forbid_hit :
  forall (b : Z) (x : Q) (sigma tau : Z) (c0 : Q) (dval : Z -> Z -> Q)
         (M L P Qh : Z) (Kt : Q),
  (2 <= b)%Z ->
  (1 <= tau)%Z ->
  (0 <= sigma)%Z ->
  (0 < c0)%Q ->
  (0 < Kt)%Q ->
  dval_pos_face dval ->
  pn7_QleT (inject_Z Qh * dval P Qh)
           (Qabs (inject_Z Qh * x - inject_Z P)) ->
  Hyp_sep sigma tau c0 dval ->
  (0 <= M)%Z ->
  (0 <= L)%Z ->
  (1 <= Qh)%Z ->
  pn7_QleT (inject_Z Qh) (pn7_powQ b M) ->
  pn7_QleT (Qabs (x - inject_Z P / inject_Z Qh) * pn7_powQ b (M + L)) Kt ->
  pn7_QltT (inject_Z (L * tau))
           (fst (vacuum_map_face sigma tau (hit_C b tau c0 Kt) b M)).
Proof.
  intros b x sigma tau c0 dval M L P Qh Kt
    Hb Htau Hsig Hc0 HKt Hdpos Hdlb Hsep HM HL HQ1 HQb Hhit.
  pose proof (hit_theorem_general b x sigma tau c0 dval M L P Qh Kt
                Hb Htau Hsig Hc0 HKt Hdpos Hdlb Hsep HM HL HQ1 HQb Hhit) as Hh.
  destruct Hh as [Hh].
  unfold vacuum_map_face, pn7_forbid_line. cbn [fst].
  apply pn7_QltT_i. apply pn7_inject_lt. exact Hh.
Defined.

(* ------------------------------------------------------------------------- *)
(* 9. Axiom-Freedom Verification                                             *)
(* ------------------------------------------------------------------------- *)

Print Assumptions pn7_powQ_inject.
Print Assumptions pn7_powQ_add.
Print Assumptions pn7_powQ_mono.
Print Assumptions pn7_powQ_collapse.
Print Assumptions pn7_Qpow_mono.
Print Assumptions pn7_hit_C_cert.
Print Assumptions hit_theorem_general.
Print Assumptions run_instance.
Print Assumptions period_instance.
Print Assumptions selfcopy_instance.
Print Assumptions pn7_face_forbid_hit.
Print Assumptions pn7_block_sum_spec.
