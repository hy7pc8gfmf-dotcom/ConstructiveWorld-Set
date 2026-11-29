(* ========================================================================= *)
(* Module   : piu_zz_tau_enclosure_base                                     *)
(* Mission.  Rational enclosure certificates for the modular magnitude      *)
(*            L_n = lcm(1..4n)/Phi_n of the pi irrationality program: the   *)
(*            tau face (eventual upper envelope c2fac*zq(zz_L)*mag <=       *)
(*            (1/6)^n behind a power cage on mag), the LOW face (eventual   *)
(*            lower envelope (1/40)^n <= ...), non-vanishing, the Vieta     *)
(*            interface |N1|^2 = (512/27)/x, and sample literal chains.     *)
(* Dependencies. piu_zz_poincare_engine (QeqT/QleT'/QneqT/QltT/BoolTrueT,   *)
(*            zq, piu_zz_qpow, piu_zz_charpoly_int, piu_zz_qpow_pos);       *)
(*            piu_zz_padic_clearing (Bid/Bid_intro/Bid_elim, zz_L, zz_Phi,  *)
(*            zz_lcm_range, zz_prodf, zz_in_Pn, zz_prodf_pos); Stdlib       *)
(*            QArith/ZArith/Arith/PArith/Lia.                               *)
(* References. Zeilberger-Zudilin arXiv:1912.06345 (discrete lcm/product    *)
(*            lemmas); the same-name ConstructiveWorld-Main baseline module.*)
(* Constructivity. All named statements are Set-carried: order predicates   *)
(*            use the engine carriers QeqT/QleT'/QneqT/QltT; boolean pins   *)
(*            use BoolTrueT; identity pins on bool/Z/nat/comparison use     *)
(*            Bid. These carriers embed their decidable Prop core as        *)
(*            single-constructor Set mirrors of the landed engine forms     *)
(*            (even/odd decision: stdlib sumbool); no other Prop enters a   *)
(*            carrier. The two rate slots HLn_rate_up/HLn_rate_lo are       *)
(*            sigT (Set), Section-parameterized and universalized at        *)
(*            section exit, so every Print Assumptions closes. Definitions  *)
(*            stay transparent; proofs end Qed as bridges over Set          *)
(*            statements; vm_compute hits concrete numeric pins only; two   *)
(*            audit-only pins recording superseded guard constants are      *)
(*            omitted (unconsumed by any module).                           *)
(* Build.    coqc -native-compiler no -q -Q <Set Live root> "" piu_zz_tau_enclosure_base.v (this directory as workdir). *)
(* ========================================================================= *)
From Stdlib Require Import QArith ZArith Arith PArith Lia.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* ================================================================== *)
(* Section H. Rational powers and the small order-carrier toolbox       *)
(* (all closed in this module)                                          *)
(* ================================================================== *)

Lemma piu_zz_QleT_refl : forall a : Q, QleT' a a.
Proof. intros a. apply qleT_intro. apply Qle_refl. Qed.

Lemma piu_zz_QleT_trans : forall a b c : Q, QleT' a b -> QleT' b c -> QleT' a c.
Proof. intros a b c [H1] [H2]. apply qleT_intro. apply (Qle_trans a b c); assumption. Qed.

Lemma piu_zz_QleT_eq_l : forall a a' b : Q, QeqT a a' -> QleT' a b -> QleT' a' b.
Proof. intros a a' b [Hq] [Hle]. apply qleT_intro. rewrite <- Hq. exact Hle. Qed.

Lemma piu_zz_QleT_eq_r : forall a b b' : Q, QeqT b b' -> QleT' a b -> QleT' a b'.
Proof. intros a b b' [Hq] [Hle]. apply qleT_intro. rewrite <- Hq. exact Hle. Qed.

Lemma piu_zz_QeqT_sym : forall a b : Q, QeqT a b -> QeqT b a.
Proof. intros a b [Hq]. apply qeqT_intro. apply (Qeq_sym a b Hq). Qed.

Lemma piu_zz_QeqT_trans : forall a b c : Q, QeqT a b -> QeqT b c -> QeqT a c.
Proof. intros a b c [H1] [H2]. apply qeqT_intro. apply (Qeq_trans a b c H1 H2). Qed.

Lemma piu_zz_QeqT_mul_l : forall x y z : Q, QeqT y z -> QeqT (x * y) (x * z)%Q.
Proof.
  intros x y z [H]. apply qeqT_intro.
  exact (Qmult_comp x x (Qeq_refl x) y z H).
Qed.

Lemma piu_zz_QeqT_mul_r : forall x y z : Q, QeqT x y -> QeqT (x * z) (y * z)%Q.
Proof.
  intros x y z [H]. apply qeqT_intro.
  exact (Qmult_comp x y H z z (Qeq_refl z)).
Qed.

Lemma piu_zz_QeqT_of_eq : forall a b : Q, a = b -> QeqT a b.
Proof. intros a b H. apply qeqT_intro. rewrite H. reflexivity. Qed.

Lemma piu_zz_Qle_of_eq : forall a b : Q, a == b -> QleT' a b.
Proof. intros a b H. apply qleT_intro. rewrite <- H. apply Qle_refl. Qed.

Lemma piu_zz_qpow_Qeq : forall (a b : Q) (n : nat), QeqT a b ->
  QeqT (piu_zz_qpow a n) (piu_zz_qpow b n)%Q.
Proof.
  intros a b n H. destruct H as [Hq].
  induction n as [|k IH].
  - apply qeqT_intro. reflexivity.
  - apply qeqT_intro. cbn [piu_zz_qpow]. destruct IH as [IH]. rewrite IH.
    rewrite Hq. reflexivity.
Qed.

Lemma piu_zz_qpow_mul : forall (a : Q) (m n : nat),
  QeqT (piu_zz_qpow a (m + n)%nat) (piu_zz_qpow a m * piu_zz_qpow a n)%Q.
Proof.
  intros a m n. induction n as [|k IH].
  - rewrite Nat.add_0_r. apply qeqT_intro. cbn [piu_zz_qpow]. ring.
  - replace (m + S k)%nat with (S (m + k))%nat by lia.
    cbn [piu_zz_qpow]. apply qeqT_intro. destruct IH as [IH]. rewrite IH. ring.
Qed.

Lemma piu_zz_qpow_pair : forall (a b : Q) (n : nat),
  QeqT (piu_zz_qpow a n * piu_zz_qpow b n) (piu_zz_qpow (a * b) n)%Q.
Proof.
  intros a b n. induction n as [|k IH].
  - apply qeqT_intro. cbn [piu_zz_qpow]. ring.
  - cbn [piu_zz_qpow]. apply qeqT_intro. destruct IH as [IH].
    transitivity ((a * b)%Q * (piu_zz_qpow a k * piu_zz_qpow b k))%Q.
    + ring.
    + rewrite IH. reflexivity.
Qed.

Lemma piu_zz_qpow_sq : forall (a : Q) (m : nat),
  QeqT (piu_zz_qpow a (2 * m)%nat) (piu_zz_qpow (a * a) m)%Q.
Proof.
  intros a m. replace (2 * m)%nat with (m + m)%nat by lia.
  apply (piu_zz_QeqT_trans _ (piu_zz_qpow a m * piu_zz_qpow a m)%Q).
  - exact (piu_zz_qpow_mul a m m).
  - exact (piu_zz_qpow_pair a a m).
Qed.

Lemma piu_zz_qpow_powbase : forall (a : Q) (k j : nat),
  QeqT (piu_zz_qpow a (j * k)%nat) (piu_zz_qpow (piu_zz_qpow a k) j)%Q.
Proof.
  intros a k j. induction j as [|i IH].
  - replace (0 * k)%nat with 0%nat by lia.
    apply qeqT_intro. cbn [piu_zz_qpow]. ring.
  - replace (S i * k)%nat with (k + i * k)%nat by lia.
    apply (piu_zz_QeqT_trans _ (piu_zz_qpow a k * piu_zz_qpow a (i * k)%nat)%Q).
    + exact (piu_zz_qpow_mul a k (i * k)%nat).
    + apply qeqT_intro.
      replace (piu_zz_qpow (piu_zz_qpow a k) (S i))%Q
        with (piu_zz_qpow a k * piu_zz_qpow (piu_zz_qpow a k) i)%Q
        by reflexivity.
      apply (piu_zz_QeqT_mul_l (piu_zz_qpow a k)
               (piu_zz_qpow a (i * k)%nat) (piu_zz_qpow (piu_zz_qpow a k) i)).
      exact IH.
Qed.

Lemma piu_zz_qpow_one : forall n : nat, QeqT (piu_zz_qpow 1%Q n) 1%Q.
Proof.
  intros n. induction n as [|k IH].
  - apply qeqT_intro. cbn [piu_zz_qpow]. reflexivity.
  - cbn [piu_zz_qpow]. apply qeqT_intro. destruct IH as [IH]. rewrite IH. ring.
Qed.

Lemma piu_zz_qpow_nonneg : forall (n : nat) (q : Q), (0 <= q)%Q ->
  QleT' 0%Q (piu_zz_qpow q n).
Proof.
  intros n q Hq. apply qleT_intro. induction n as [|k IH].
  - cbn [piu_zz_qpow]. unfold Qle, Qnum, Qden. cbn. lia.
  - cbn [piu_zz_qpow]. apply Qmult_le_0_compat; assumption.
Qed.

Lemma piu_zz_qpow_mono : forall (n : nat) (a b : Q), (0 <= a)%Q -> (a <= b)%Q ->
  QleT' (piu_zz_qpow a n) (piu_zz_qpow b n).
Proof.
  intros n a b Ha Hab. induction n as [|k IH].
  - apply piu_zz_QleT_refl.
  - cbn [piu_zz_qpow]. apply qleT_intro. apply Qmult_le_compat_nonneg.
    + split; [exact Ha | exact Hab].
    + split; [destruct (piu_zz_qpow_nonneg k a Ha) as [H1]; exact H1 | destruct IH as [IH]; exact IH].
Qed.

Lemma piu_zz_qpow_anti_exp : forall (a : Q) (n p : nat), (0 < a)%Q -> (a <= 1)%Q ->
  (n <= p)%nat -> QleT' (piu_zz_qpow a p) (piu_zz_qpow a n).
Proof.
  intros a n p Ha Hap Hnp.
  replace p with (n + (p - n))%nat by lia.
  apply (piu_zz_QleT_trans (piu_zz_qpow a (n + (p - n))%nat)
           (piu_zz_qpow a n * piu_zz_qpow a (p - n))%Q (piu_zz_qpow a n)).
  - apply (piu_zz_QleT_eq_r (piu_zz_qpow a (n + (p - n))%nat)
             (piu_zz_qpow a (n + (p - n))%nat)
             (piu_zz_qpow a n * piu_zz_qpow a (p - n))%Q).
    + exact (piu_zz_qpow_mul a n (p - n)%nat).
    + apply piu_zz_QleT_refl.
  - assert (Hle1 : QleT' (piu_zz_qpow a (p - n)) 1%Q).
    { apply (piu_zz_QleT_eq_r (piu_zz_qpow a (p - n)) (piu_zz_qpow 1%Q (p - n)) 1%Q).
      - apply piu_zz_qpow_one.
      - apply (piu_zz_qpow_mono (p - n) a 1%Q (Qlt_le_weak 0%Q a Ha) Hap). }
    destruct Hle1 as [Hle1].
    apply (piu_zz_QleT_eq_r (piu_zz_qpow a n * piu_zz_qpow a (p - n))%Q
             (piu_zz_qpow a n * 1%Q) (piu_zz_qpow a n)).
    + apply qeqT_intro. ring.
    + apply qleT_intro.
      apply (Qmult_le_compat_nonneg (piu_zz_qpow a n) (piu_zz_qpow a n)
               (piu_zz_qpow a (p - n)) 1%Q).
      * split; [destruct (piu_zz_qpow_nonneg n a ltac:(apply (Qlt_le_weak 0%Q a Ha))) as [H1]; exact H1 | apply Qle_refl].
      * split; [destruct (piu_zz_qpow_nonneg (p - n)%nat a ltac:(apply (Qlt_le_weak 0%Q a Ha))) as [H1]; exact H1 | exact Hle1].
Qed.

Lemma piu_zz_mul3_mono : forall a b c a' b' c' : Q,
  QleT' a a' -> QleT' b b' -> QleT' c c' ->
  (0 <= a)%Q -> (0 <= b)%Q -> (0 <= c)%Q ->
  QleT' (a * b * c) (a' * b' * c').
Proof.
  intros a b c a' b' c' Ha Hb Hc Ha0 Hb0 Hc0.
  destruct Ha as [Ha]. destruct Hb as [Hb]. destruct Hc as [Hc].
  assert (Ha'0 : (0 <= a')%Q) by (apply (Qle_trans 0%Q a a'); assumption).
  assert (Hb'0 : (0 <= b')%Q) by (apply (Qle_trans 0%Q b b'); assumption).
  apply qleT_intro.
  apply Qmult_le_compat_nonneg.
  - split.
    + apply Qmult_le_0_compat; assumption.
    + apply Qmult_le_compat_nonneg; [split; assumption | split; assumption].
  - split; [exact Hc0 | exact Hc].
Qed.

Lemma piu_zz_bernoulli_1526 : forall i : nat,
  QleT' (1 + zq (Z.of_nat i) * ((1) # 1525)%Q)
        (piu_zz_qpow (1 + ((1) # 1525)%Q) i).
Proof.
  intros i. apply qleT_intro. induction i as [|k IH].
  - cbn [piu_zz_qpow]. unfold zq, Qle, Qnum, Qden, Qmult, Qplus. cbn [Qnum Qden]. lia.
  - assert (Fut : (0 <= zq (Z.of_nat k) * ((1) # 1525)%Q)%Q).
    { apply Qmult_le_0_compat.
      - unfold zq, Qle, Qnum, Qden; cbn [Qnum Qden]. lia.
      - unfold Qle, Qnum, Qden; cbn; lia. }
    assert (HzS : zq (Z.of_nat (S k)) == (zq (Z.of_nat k) + 1)%Q).
    { unfold zq, Qeq, Qnum, Qden, Qplus, Qmult. cbn [Qnum Qden]. lia. }
    cbn [piu_zz_qpow]. rewrite HzS.
    apply (Qle_trans _ (piu_zz_qpow (1 + ((1) # 1525)%Q) k
                      + ((1) # 1525)%Q * piu_zz_qpow (1 + ((1) # 1525)%Q) k)%Q).
    + apply (Qle_trans _ ((1 + zq (Z.of_nat k) * ((1) # 1525)%Q)
                         + ((1) # 1525)%Q)%Q).
      * assert (E : (1 + (zq (Z.of_nat k) + 1) * ((1) # 1525)%Q
                     == (1 + zq (Z.of_nat k) * ((1) # 1525)%Q)
                        + ((1) # 1525)%Q)%Q) by ring.
        rewrite E. apply Qle_refl.
      * apply Qplus_le_compat.
        -- exact IH.
        -- apply (Qle_trans ((1) # 1525)%Q (1 * ((1) # 1525)%Q)%Q).
           ++ destruct (piu_zz_Qle_of_eq ((1) # 1525)%Q (1 * ((1) # 1525)%Q)%Q
                          (Qeq_sym (1 * ((1) # 1525)%Q) ((1) # 1525)%Q
                             (Qmult_1_l ((1) # 1525)%Q))) as [Hq1].
              exact Hq1.
           ++ rewrite (Qmult_comm ((1) # 1525)%Q
                         (piu_zz_qpow (1 + ((1) # 1525)%Q) k)).
              apply (Qmult_le_compat_r 1%Q
                       (piu_zz_qpow (1 + ((1) # 1525)%Q) k) ((1) # 1525)%Q).
              ** apply (Qle_trans 1%Q
                           (1 + zq (Z.of_nat k) * ((1) # 1525)%Q)%Q).
                 --- apply (Qplus_le_compat 1%Q 1%Q 0%Q
                              (zq (Z.of_nat k) * ((1) # 1525)%Q)).
                     +++ apply Qle_refl.
                     +++ exact Fut.
                 --- exact IH.
              ** unfold Qle, Qnum, Qden; cbn; lia.
    + assert (Hr : (1 + ((1) # 1525)%Q) * piu_zz_qpow (1 + ((1) # 1525)%Q) k
                   == piu_zz_qpow (1 + ((1) # 1525)%Q) k
                      + ((1) # 1525)%Q * piu_zz_qpow (1 + ((1) # 1525)%Q) k)
          by ring.
      rewrite Hr. apply Qle_refl.
Qed.

Lemma piu_zz_qinv_anti : forall x y : Q, (0 < x)%Q -> (0 < y)%Q -> (y <= x)%Q ->
  QleT' (/x) (/y).
Proof.
  intros x y Hx Hy Hle. apply qleT_intro.
  assert (Hxy : (0 < x * y)%Q) by (apply Qmult_lt_0_compat; assumption).
  apply (Qmult_lt_0_le_reg_r (/x) (/y) (x * y)); [exact Hxy |].
  assert (Hx0 : ~ x == 0%Q).
  { intro He. rewrite He in Hx. exact (Qlt_irrefl 0%Q Hx). }
  assert (Hy0 : ~ y == 0%Q).
  { intro He. rewrite He in Hy. exact (Qlt_irrefl 0%Q Hy). }
  assert (E1 : /x * (x * y) == y%Q).
  { rewrite Qmult_assoc. rewrite (Qmult_comm (/x) x).
    rewrite (Qmult_inv_r x Hx0). apply Qmult_1_l. }
  assert (E2 : /y * (x * y) == x%Q).
  { rewrite (Qmult_comm (/y) (x * y)).
    rewrite <- Qmult_assoc.
    rewrite (Qmult_inv_r y Hy0). apply Qmult_1_r. }
  rewrite E1, E2. exact Hle.
Qed.

(* Divider anti-tone: for 0 < a, 0 < c and c <= x, the quotient a / x is   *)
(* anti-tone in the denominator.                                          *)
Lemma piu_zz_qdiv_anti : forall a x c : Q, (0 < a)%Q -> (0 < c)%Q -> (c <= x)%Q ->
  QleT' (a / x) (a / c).
Proof.
  intros a x c Ha Hc Hcx. apply qleT_intro.
  assert (Hx : (0 < x)%Q) by (apply (Qlt_le_trans 0%Q c x); assumption).
  assert (Hinv0 : QleT' (/x) (/c)) by (apply piu_zz_qinv_anti; assumption).
  destruct Hinv0 as [Hinv].
  unfold Qdiv.
  rewrite (Qmult_comm a (/x)). rewrite (Qmult_comm a (/c)).
  apply (Qmult_le_compat_r (/x) (/c) a).
  - exact Hinv.
  - apply Qlt_le_weak. exact Ha.
Qed.

(* ================================================================== *)
(* Section A. Constants (the enclosing windows of the tau and LOW faces) *)
(* ================================================================== *)

Section PiuzzTauEnclosure.

Definition piu_zz_rho_u : Q := (13 # 400)%Q.
Definition piu_zz_rho_l : Q := (294 # 10000)%Q.
Definition piu_zz_lam_u : Q := (29 # 1)%Q.
Definition piu_zz_lam_l : Q := (28 # 1)%Q.
Definition piu_zz_n0zz : nat := (4600 + 4600)%nat.

(* ================================================================== *)
(* Section B. Pure Q certificate pins (concrete-numeric boolean and      *)
(* comparison pins; Q has no boolean strict-less comparison in this      *)
(* environment, so the sign pins use the Qcompare ?= form)               *)
(* ================================================================== *)

(* B1a. Sign pin: charpoly_int is negative at 18000 (Qcompare form). *)
Lemma piu_zz_N3lo_sign :
  Bid comparison ((piu_zz_charpoly_int ((18000) # 1)%Q) ?= 0%Q)%Q Lt.
Proof. apply Bid_intro. vm_compute. reflexivity. Qed.

(* B1b/B1c. Upper sign pin at 21900 (the post-widening window form). *)
Lemma piu_zz_N3hi_sign :
  Bid comparison (0%Q ?= (piu_zz_charpoly_int ((21900) # 1)%Q))%Q Lt.
Proof. apply Bid_intro. vm_compute. reflexivity. Qed.

(* B2a. rho_u window closure: 512*160000 < 169*(27*18000). *)
Lemma piu_zz_rho_u_win : BoolTrueT ((512 * 160000 <? 169 * (27 * 18000))%Z).
Proof. apply boolTrueT_intro. vm_compute. reflexivity. Qed.

(* B2b. rho_l window closure: 86436*(27*21900) < 512*10^8. *)
Lemma piu_zz_rho_l_win : BoolTrueT ((86436 * (27 * 21900) <? 512 * 100000000)%Z).
Proof. apply boolTrueT_intro. vm_compute. reflexivity. Qed.

(* B4. The three tau closure margins. *)
Lemma piu_zz_tau_margin : BoolTrueT ((9 * 142129 <=? 8 * 160000)%Z).
Proof. apply boolTrueT_intro. vm_compute. reflexivity. Qed.
Lemma piu_zz_tau_step : BoolTrueT ((5116644 <? 5120000)%Z).
Proof. apply boolTrueT_intro. vm_compute. reflexivity. Qed.
Lemma piu_zz_tau_pref : BoolTrueT ((2262 <=? 3200)%Z).
Proof. apply boolTrueT_intro. vm_compute. reflexivity. Qed.

(* Step bound: 5116644/5120000 <= 1 - 1/1526. *)
Lemma piu_zz_tau_step_k : BoolTrueT ((5116644 * 1526 <=? 1525 * 5120000)%Z).
Proof. apply boolTrueT_intro. vm_compute. reflexivity. Qed.

(* Closed-form guard witnesses: at even m = 3052, 4*step^m <= 1; at odd   *)
(* m = 4578, (377/100)*step^m <= 1.                                       *)
Lemma piu_zz_tau_even_guard :
  BoolTrueT (Qle_bool ((4 # 1)%Q * piu_zz_qpow (5116644 # 5120000) 3052)
                       (1 # 1)%Q).
Proof.
  apply boolTrueT_intro.
  assert (Hs0 : (0 <= (5116644 # 5120000)%Q)%Q)
    by (unfold Qle, Qnum, Qden; cbn; lia).
  assert (HB0 : (0 <= piu_zz_qpow (5116644 # 5120000) 16)%Q).
  { destruct (piu_zz_qpow_nonneg 16%nat (5116644 # 5120000)%Q Hs0) as [H0].
    exact H0. }
  assert (H16b : Qle_bool (piu_zz_qpow (5116644 # 5120000) 16)
                   ((99 # 100)%Q) = true)
    by (vm_compute; reflexivity).
  assert (H16 : (piu_zz_qpow (5116644 # 5120000) 16 <= (99 # 100)%Q)%Q).
  { unfold Qle. exact (proj1 (Z.leb_le _ _) H16b). }
  assert (Hfinb : Qle_bool (piu_zz_qpow ((99 # 100)%Q) 190
                            * ((4 # 1)%Q * piu_zz_qpow (5116644 # 5120000) 12))
                   (1 # 1)%Q = true)
    by (vm_compute; reflexivity).
  assert (Hfin : (piu_zz_qpow ((99 # 100)%Q) 190
                    * ((4 # 1)%Q * piu_zz_qpow (5116644 # 5120000) 12)
                    <= (1 # 1)%Q)%Q).
  { unfold Qle. exact (proj1 (Z.leb_le _ _) Hfinb). }
  assert (Hgoal : (((4 # 1)%Q * piu_zz_qpow (5116644 # 5120000) 3052)
                   <= (1 # 1)%Q)%Q).
  { replace (3052)%nat with (190 * 16 + 12)%nat by reflexivity.
    destruct (piu_zz_qpow_mul (5116644 # 5120000)%Q (190 * 16)%nat 12%nat)
      as [Hm].
    rewrite Hm.
    destruct (piu_zz_qpow_powbase (5116644 # 5120000)%Q 16%nat 190%nat)
      as [Hp].
    rewrite Hp.
    destruct (piu_zz_qpow_mono 190%nat (piu_zz_qpow (5116644 # 5120000) 16)
                ((99 # 100)%Q) HB0 H16) as [Hmono].
    assert (HX0 : (0 <= ((4 # 1)%Q
                          * piu_zz_qpow (5116644 # 5120000) 12)%Q)%Q).
    { apply Qmult_le_0_compat.
      - unfold Qle, Qnum, Qden; cbn; lia.
      - exact HB0. }
    assert (E : ((4 # 1)%Q
                   * (piu_zz_qpow (piu_zz_qpow (5116644 # 5120000) 16) 190
                      * piu_zz_qpow (5116644 # 5120000) 12)
                 == piu_zz_qpow (piu_zz_qpow (5116644 # 5120000) 16) 190
                    * ((4 # 1)%Q * piu_zz_qpow (5116644 # 5120000) 12))%Q)
      by ring.
    rewrite E.
    apply (Qle_trans _ (piu_zz_qpow ((99 # 100)%Q) 190
                          * ((4 # 1)%Q
                             * piu_zz_qpow (5116644 # 5120000) 12))%Q).
    - apply (Qmult_le_compat_r _ _
               ((4 # 1)%Q * piu_zz_qpow (5116644 # 5120000) 12)%Q).
      + exact Hmono.
      + exact HX0.
    - exact Hfin. }
  unfold Qle_bool.
  apply (proj2 (Z.leb_le _ _)).
  exact Hgoal.
Qed.
Lemma piu_zz_tau_odd_guard :
  BoolTrueT (Qle_bool ((2262 # 400)%Q * piu_zz_qpow (5116644 # 5120000) 4578)
                       (1 # 1)%Q).
Proof.
  apply boolTrueT_intro.
  assert (Hs0 : (0 <= (5116644 # 5120000)%Q)%Q)
    by (unfold Qle, Qnum, Qden; cbn; lia).
  assert (HB0 : (0 <= piu_zz_qpow (5116644 # 5120000) 16)%Q).
  { destruct (piu_zz_qpow_nonneg 16%nat (5116644 # 5120000)%Q Hs0) as [H0].
    exact H0. }
  assert (H16b : Qle_bool (piu_zz_qpow (5116644 # 5120000) 16)
                   ((99 # 100)%Q) = true)
    by (vm_compute; reflexivity).
  assert (H16 : (piu_zz_qpow (5116644 # 5120000) 16 <= (99 # 100)%Q)%Q).
  { unfold Qle. exact (proj1 (Z.leb_le _ _) H16b). }
  assert (Hfinb : Qle_bool (piu_zz_qpow ((99 # 100)%Q) 286
                            * ((2262 # 400)%Q
                               * piu_zz_qpow (5116644 # 5120000) 2))
                   (1 # 1)%Q = true)
    by (vm_compute; reflexivity).
  assert (Hfin : (piu_zz_qpow ((99 # 100)%Q) 286
                    * ((2262 # 400)%Q * piu_zz_qpow (5116644 # 5120000) 2)
                    <= (1 # 1)%Q)%Q).
  { unfold Qle. exact (proj1 (Z.leb_le _ _) Hfinb). }
  assert (Hgoal : (((2262 # 400)%Q * piu_zz_qpow (5116644 # 5120000) 4578)
                   <= (1 # 1)%Q)%Q).
  { replace (4578)%nat with (286 * 16 + 2)%nat by reflexivity.
    destruct (piu_zz_qpow_mul (5116644 # 5120000)%Q (286 * 16)%nat 2%nat)
      as [Hm].
    rewrite Hm.
    destruct (piu_zz_qpow_powbase (5116644 # 5120000)%Q 16%nat 286%nat)
      as [Hp].
    rewrite Hp.
    destruct (piu_zz_qpow_mono 286%nat (piu_zz_qpow (5116644 # 5120000) 16)
                ((99 # 100)%Q) HB0 H16) as [Hmono].
    assert (HX0 : (0 <= ((2262 # 400)%Q
                          * piu_zz_qpow (5116644 # 5120000) 2)%Q)%Q).
    { apply Qmult_le_0_compat.
      - unfold Qle, Qnum, Qden; cbn; lia.
      - destruct (piu_zz_qpow_nonneg 2%nat (5116644 # 5120000)%Q Hs0)
          as [H2].
        exact H2. }
    assert (E : ((2262 # 400)%Q
                   * (piu_zz_qpow (piu_zz_qpow (5116644 # 5120000) 16) 286
                      * piu_zz_qpow (5116644 # 5120000) 2)
                 == piu_zz_qpow (piu_zz_qpow (5116644 # 5120000) 16) 286
                    * ((2262 # 400)%Q
                       * piu_zz_qpow (5116644 # 5120000) 2))%Q)
      by ring.
    rewrite E.
    apply (Qle_trans _ (piu_zz_qpow ((99 # 100)%Q) 286
                          * ((2262 # 400)%Q
                             * piu_zz_qpow (5116644 # 5120000) 2))%Q).
    - apply (Qmult_le_compat_r _ _
               ((2262 # 400)%Q * piu_zz_qpow (5116644 # 5120000) 2)%Q).
      + exact Hmono.
      + exact HX0.
    - exact Hfin. }
  unfold Qle_bool.
  apply (proj2 (Z.leb_le _ _)).
  exact Hgoal.
Qed.

(* B5. LOW closure margins. *)
Lemma piu_zz_low_margin : BoolTrueT ((100000000 <=? 50 * (8232 * 8232))%Z).
Proof. apply boolTrueT_intro. vm_compute. reflexivity. Qed.
Lemma piu_zz_rho_l_above_cage : BoolTrueT ((13 * 10000 <? 294 * 800)%Z).
Proof. apply boolTrueT_intro. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(* Section B2. Vieta elimination interfaces (pure Q implication forms:   *)
(* |N1|^2 = (512/27)/x; the premise x > 0 and the enclosing windows are  *)
(* supplied by the consumer's certificates)                              *)
(* ================================================================== *)

Lemma piu_zz_rho_u_sq : QeqT (piu_zz_qpow piu_zz_rho_u 2) ((169) # 160000)%Q.
Proof. apply qeqT_intro. unfold piu_zz_rho_u. cbn [piu_zz_qpow]. ring. Qed.

Lemma piu_zz_rho_l_sq :
  QeqT (piu_zz_qpow piu_zz_rho_l 2) ((86436) # 100000000)%Q.
Proof. apply qeqT_intro. unfold piu_zz_rho_l. cbn [piu_zz_qpow]. ring. Qed.

Lemma piu_zz_lamrho_u : QeqT (piu_zz_lam_u * piu_zz_rho_u) (377 # 400)%Q.
Proof. apply qeqT_intro. unfold piu_zz_lam_u, piu_zz_rho_u. ring. Qed.

Lemma piu_zz_absN1sq_lt_rho_u : forall x : Q, (((18000) # 1) <= x)%Q ->
  QleT' ((512 # 27)%Q / x) (piu_zz_qpow piu_zz_rho_u 2).
Proof.
  intros x Hx.
  apply (piu_zz_QleT_trans ((512 # 27)%Q / x)
           ((512 # 27)%Q / ((18000) # 1)%Q) (piu_zz_qpow piu_zz_rho_u 2)).
  - apply (piu_zz_qdiv_anti ((512) # 27)%Q x ((18000) # 1)%Q).
    + unfold Qlt, Qnum, Qden; cbn; lia.
    + unfold Qlt, Qnum, Qden; cbn; lia.
    + exact Hx.
  - apply (piu_zz_QleT_eq_r ((512 # 27)%Q / ((18000) # 1)%Q)
             ((169) # 160000)%Q (piu_zz_qpow piu_zz_rho_u 2)).
    + apply piu_zz_QeqT_sym. apply piu_zz_rho_u_sq.
    + apply qleT_intro. unfold Qle, Qdiv, Qinv, Qmult, Qnum, Qden; cbn; lia.
Qed.

Lemma piu_zz_rho_l_lt_absN1sq : forall x : Q, (0 < x)%Q -> (x <= (21900) # 1)%Q ->
  QleT' (piu_zz_qpow piu_zz_rho_l 2) ((512 # 27)%Q / x).
Proof.
  intros x Hx0 Hx.
  apply (piu_zz_QleT_trans (piu_zz_qpow piu_zz_rho_l 2)
           ((512 # 27)%Q / ((21900) # 1)%Q) ((512 # 27)%Q / x)).
  - apply (piu_zz_QleT_eq_l (piu_zz_qpow piu_zz_rho_l 2)
             ((86436) # 100000000)%Q ((512 # 27)%Q / ((21900) # 1)%Q)).
    + apply piu_zz_QeqT_sym. apply piu_zz_rho_l_sq.
    + apply qleT_intro. unfold Qle, Qdiv, Qinv, Qmult, Qnum, Qden; cbn; lia.
  - apply (piu_zz_qdiv_anti ((512) # 27)%Q ((21900) # 1)%Q x).
    + unfold Qlt, Qnum, Qden; cbn; lia.
    + exact Hx0.
    + exact Hx.
Qed.

(* ================================================================== *)
(* Section C. Auxiliary face (pure Q/nat closed forms)                   *)
(* ================================================================== *)

Definition piu_zz_fl (n : nat) : nat := Nat.div (5 * n) 2.
Definition piu_zz_c2fac (n : nat) : Q :=
  (1 # Pos.of_nat (2 ^ Nat.sub (piu_zz_fl n) 2))%Q.

Lemma piu_zz_fl_ge2 : forall n : nat, (1 <= n)%nat ->
  BoolTrueT (Nat.leb 2 (piu_zz_fl n)).
Proof.
  intros n Hn. apply boolTrueT_intro.
  apply (proj2 (Nat.leb_le 2 (piu_zz_fl n))). unfold piu_zz_fl.
  assert (H2 : (2 <> 0)%nat) by lia.
  pose proof (Nat.div_mod (5 * n) 2 H2) as Hd.
  pose proof (Nat.mod_upper_bound (5 * n) 2 H2) as Hb.
  lia.
Qed.

Lemma piu_zz_fl_even : forall m : nat,
  Bid nat (piu_zz_fl (2 * m)%nat) (5 * m)%nat.
Proof.
  intros m. apply Bid_intro. unfold piu_zz_fl.
  replace (5 * (2 * m))%nat with ((5 * m) * 2)%nat by lia.
  apply Nat.div_mul. lia.
Qed.

Lemma piu_zz_c2fac_even_canon : forall m : nat, (1 <= m)%nat ->
  QeqT (piu_zz_c2fac (2 * m)%nat) ((1) # Pos.of_nat (2 ^ (5 * m - 2)))%Q.
Proof.
  intros m Hm. apply qeqT_intro. unfold piu_zz_c2fac.
  pose proof (Bid_elim nat (piu_zz_fl (2 * m)%nat) (5 * m)%nat
                (piu_zz_fl_even m)) as He.
  rewrite He. reflexivity.
Qed.

Lemma piu_zz_c2fac_odd_canon : forall m : nat,
  QeqT (piu_zz_c2fac (2 * m + 1)%nat) ((1) # Pos.of_nat (2 ^ (5 * m)))%Q.
Proof.
  intros m. apply qeqT_intro.
  assert (H2 : (2 <> 0)%nat) by lia.
  pose proof (Nat.div_mod (5 * (2 * m + 1)) 2 H2) as Hd.
  pose proof (Nat.mod_upper_bound (5 * (2 * m + 1)) 2 H2) as Hb.
  assert (Hfl : Nat.div (5 * (2 * m + 1)) 2 = (5 * m + 2)%nat) by lia.
  unfold piu_zz_c2fac, piu_zz_fl. rewrite Hfl.
  replace (5 * m + 2 - 2)%nat with (5 * m)%nat by lia.
  reflexivity.
Qed.

Lemma piu_zz_qpow_inv32 : forall m : nat,
  QeqT (piu_zz_qpow (1 # 32)%Q m) ((1) # Pos.of_nat (32 ^ m))%Q.
Proof.
  intros m. induction m as [|k IH].
  - apply qeqT_intro. cbn [piu_zz_qpow]. reflexivity.
  - rewrite Nat.pow_succ_r by lia.
    assert (Hn2 : (32 ^ k <> 0)%nat) by (apply Nat.pow_nonzero; lia).
    cbn [piu_zz_qpow]. apply qeqT_intro. destruct IH as [IH]. rewrite IH.
    rewrite Nat2Pos.inj_mul by (solve [lia | assumption]).
    cbn [Pos.of_nat].
    unfold Qeq, Qmult, Qnum, Qden. lia.
Qed.

Lemma piu_zz_c2fac_even : forall m : nat, (1 <= m)%nat ->
  QeqT (piu_zz_c2fac (2 * m)%nat) (zq 4 * piu_zz_qpow (1 # 32)%Q m)%Q.
Proof.
  intros m Hm.
  apply (piu_zz_QeqT_trans (piu_zz_c2fac (2 * m)%nat)
           ((1) # Pos.of_nat (2 ^ (5 * m - 2)))%Q
           (zq 4 * piu_zz_qpow (1 # 32)%Q m)%Q).
  - exact (piu_zz_c2fac_even_canon m Hm).
  - apply qeqT_intro.
    destruct (piu_zz_qpow_inv32 m) as [Hi]. rewrite Hi.
  assert (Hpow : (32 ^ m)%nat = (4 * 2 ^ (5 * m - 2))%nat).
  { replace 32%nat with ((2 ^ 5)%nat) at 1 by reflexivity.
    rewrite <- Nat.pow_mul_r.
    replace (5 * m)%nat with (2 + (5 * m - 2))%nat at 1 by lia.
    rewrite Nat.pow_add_r. reflexivity. }
  rewrite Hpow.
  assert (Hn1 : (4 <> 0)%nat) by lia.
  assert (Hn2 : (2 ^ (5 * m - 2) <> 0)%nat) by (apply Nat.pow_nonzero; lia).
  assert (Hrel : Z.pos (1 * Pos.of_nat (4 * 2 ^ (5 * m - 2)))%positive
                 = (4 * 1 * Z.pos (Pos.of_nat (2 ^ (5 * m - 2))))%Z).
  { rewrite Nat2Pos.inj_mul by assumption.
    cbn [Pos.of_nat]. lia. }
  unfold zq, Qeq, Qmult, Qnum, Qden. rewrite Hrel. lia.
Qed.

Lemma piu_zz_c2fac_odd : forall m : nat,
  QeqT (piu_zz_c2fac (2 * m + 1)%nat) (piu_zz_qpow (1 # 32)%Q m)%Q.
Proof.
  intros m.
  apply (piu_zz_QeqT_trans (piu_zz_c2fac (2 * m + 1)%nat)
           ((1) # Pos.of_nat (2 ^ (5 * m)))%Q (piu_zz_qpow (1 # 32)%Q m)).
  - apply piu_zz_c2fac_odd_canon.
  - apply (piu_zz_QeqT_trans ((1) # Pos.of_nat (2 ^ (5 * m)))%Q
             ((1) # Pos.of_nat (32 ^ m))%Q (piu_zz_qpow (1 # 32)%Q m)).
    + apply piu_zz_QeqT_of_eq.
      assert (Hpow : (32 ^ m)%nat = (2 ^ (5 * m))%nat).
      { replace 32%nat with ((2 ^ 5)%nat) at 1 by reflexivity.
        rewrite Nat.pow_mul_r. reflexivity. }
      rewrite Hpow. reflexivity.
    + apply piu_zz_QeqT_sym. apply piu_zz_qpow_inv32.
Qed.

(* Geometric decay kernel at the frozen ratio k = 1526 (specialized      *)
(* literal form; the generic-k symbol-denominator form is avoided).      *)
Lemma piu_zz_base1526_prod : QeqT ((1526 # 1525)%Q * (1525 # 1526)%Q) 1%Q.
Proof. apply qeqT_intro. ring. Qed.

Lemma piu_zz_geo_1526 : forall j : nat,
  QleT' (piu_zz_qpow (1525 # 1526)%Q (j * 1526)%nat) (piu_zz_qpow (1 # 2)%Q j).
Proof.
  intros j.
  apply (piu_zz_QleT_trans _ (piu_zz_qpow (piu_zz_qpow (1525 # 1526)%Q 1526) j)).
  - eapply piu_zz_QleT_eq_r.
    + exact (piu_zz_qpow_powbase (1525 # 1526)%Q 1526 j).
    + apply piu_zz_QleT_refl.
  - apply (piu_zz_qpow_mono j (piu_zz_qpow (1525 # 1526)%Q 1526) ((1) # 2)%Q).
    + destruct (piu_zz_qpow_nonneg 1526 ((1525) # 1526)%Q
                 ltac:(unfold Qle, Qnum, Qden; cbn; lia)) as [H1].
      exact H1.
    + assert (Hpos1526 : (0 < (1525) # 1526)%Q)
        by (unfold Qlt, Qnum, Qden; cbn; lia).
      assert (Hcore : QleT' (piu_zz_qpow (1525 # 1526)%Q 1526) ((1) # 2)%Q).
      { destruct (piu_zz_qpow_pos 1526 ((1525) # 1526)%Q Hpos1526) as [Hpos].
        assert (Hb2 : (2 <= piu_zz_qpow (1526 # 1525)%Q 1526)%Q).
        { apply (Qle_trans 2%Q
                   (1 + zq (Z.of_nat 1526) * ((1) # 1525)%Q)%Q
                   (piu_zz_qpow (1 + ((1) # 1525)%Q) 1526)).
          - unfold zq, Qle, Qnum, Qden, Qplus, Qmult; cbn [Qnum Qden]; lia.
          - destruct (piu_zz_bernoulli_1526 1526) as [Hb26]. exact Hb26. }
        assert (Hprod : piu_zz_qpow (1526 # 1525)%Q 1526
                        * piu_zz_qpow (1525 # 1526)%Q 1526 == 1%Q).
        { assert (Hpt : QeqT (piu_zz_qpow (1526 # 1525)%Q 1526
                              * piu_zz_qpow (1525 # 1526)%Q 1526) 1%Q).
          { apply (piu_zz_QeqT_trans _
                     (piu_zz_qpow ((1526 # 1525)%Q * (1525 # 1526)%Q) 1526)).
            - exact (piu_zz_qpow_pair (1526 # 1525)%Q (1525 # 1526)%Q 1526).
            - apply (piu_zz_QeqT_trans _ (piu_zz_qpow 1%Q 1526) 1%Q).
              + apply piu_zz_qpow_Qeq. apply piu_zz_base1526_prod.
              + apply piu_zz_qpow_one. }
          destruct Hpt as [Hpr]. exact Hpr. }
        assert (H2le : (2 * piu_zz_qpow (1525 # 1526)%Q 1526
                        <= piu_zz_qpow (1526 # 1525)%Q 1526
                           * piu_zz_qpow (1525 # 1526)%Q 1526)%Q).
        { apply Qmult_le_compat_r;
            [exact Hb2 | apply (Qlt_le_weak 0%Q _); exact Hpos]. }
        rewrite Hprod in H2le.
        rewrite (Qmult_comm 2%Q (piu_zz_qpow (1525 # 1526)%Q 1526)) in H2le.
        assert (Hh2 : ((1 # 2)%Q * 2%Q) == 1%Q) by ring.
        apply qleT_intro.
        apply (Qmult_lt_0_le_reg_r (piu_zz_qpow (1525 # 1526)%Q 1526)
                 ((1 # 2)%Q) ((2 # 1)%Q)).
        - unfold Qlt, Qnum, Qden; cbn; lia.
        - rewrite Hh2. exact H2le. }
      destruct Hcore as [Hcr]. exact Hcr.
Qed.

(* Closed-form base-square lemmas. *)
Lemma piu_zz_qpow_sq_Qeq : forall (a B : Q) (m : nat), QeqT (a * a) B ->
  QeqT (piu_zz_qpow a (2 * m)%nat) (piu_zz_qpow B m)%Q.
Proof.
  intros a B m H.
  apply (piu_zz_QeqT_trans _ (piu_zz_qpow (a * a) m)).
  - apply piu_zz_qpow_sq.
  - apply piu_zz_qpow_Qeq. exact H.
Qed.

Lemma piu_zz_q36 : forall m : nat,
  QeqT (piu_zz_qpow (1 # 6)%Q (2 * m)%nat) (piu_zz_qpow (1 # 36)%Q m)%Q.
Proof. intros m. apply piu_zz_qpow_sq_Qeq. apply qeqT_intro. ring. Qed.

Lemma piu_zz_q40 : forall m : nat,
  QeqT (piu_zz_qpow (1 # 40)%Q (2 * m)%nat) (piu_zz_qpow (1 # 1600)%Q m)%Q.
Proof. intros m. apply piu_zz_qpow_sq_Qeq. apply qeqT_intro. ring. Qed.

Lemma piu_zz_qpow_half2 : QeqT (piu_zz_qpow (1 # 2)%Q 2) ((1) # 4)%Q.
Proof. apply qeqT_intro. cbn [piu_zz_qpow]. ring. Qed.

Lemma piu_zz_qpow_half3 : QeqT (piu_zz_qpow (1 # 2)%Q 3) ((1) # 8)%Q.
Proof. apply qeqT_intro. cbn [piu_zz_qpow]. ring. Qed.

(* tau-side pairing/merge identities. *)
Lemma piu_zz_tau_pair_eq : forall m : nat,
  QeqT (piu_zz_qpow piu_zz_lam_u (2 * m)%nat * piu_zz_qpow piu_zz_rho_u (2 * m)%nat)
       (piu_zz_qpow (142129 # 160000)%Q m)%Q.
Proof.
  intros m.
  apply (piu_zz_QeqT_trans _
           (piu_zz_qpow (piu_zz_lam_u * piu_zz_rho_u)%Q (2 * m)%nat)).
  - apply piu_zz_qpow_pair.
  - apply (piu_zz_QeqT_trans _
             (piu_zz_qpow ((piu_zz_lam_u * piu_zz_rho_u)%Q
                           * (piu_zz_lam_u * piu_zz_rho_u)%Q) m)).
    + apply piu_zz_qpow_sq.
    + apply piu_zz_qpow_Qeq. apply qeqT_intro.
      unfold piu_zz_lam_u, piu_zz_rho_u. ring.
Qed.

Lemma piu_zz_tau_merge_eq : forall m : nat,
  QeqT (piu_zz_qpow (1 # 32)%Q m * piu_zz_qpow (142129 # 160000)%Q m)
       (piu_zz_qpow (5116644 # 5120000)%Q m * piu_zz_qpow (1 # 36)%Q m)%Q.
Proof.
  intros m.
  apply (piu_zz_QeqT_trans _
           (piu_zz_qpow ((1 # 32)%Q * (142129 # 160000)%Q) m)).
  - apply piu_zz_qpow_pair.
  - apply (piu_zz_QeqT_trans _
             (piu_zz_qpow ((5116644 # 5120000)%Q * (1 # 36)%Q) m)).
    + apply piu_zz_qpow_Qeq. apply qeqT_intro. ring.
    + apply piu_zz_QeqT_sym. apply piu_zz_qpow_pair.
Qed.

Lemma piu_zz_low_merge_eq : forall m : nat,
  QeqT (piu_zz_qpow (1 # 32)%Q m * piu_zz_qpow (67765824 # 100000000)%Q m)
       (piu_zz_qpow (67765824 # 3200000000)%Q m)%Q.
Proof.
  intros m.
  apply (piu_zz_QeqT_trans _
           (piu_zz_qpow ((1 # 32)%Q * (67765824 # 100000000)%Q) m)).
  - apply piu_zz_qpow_pair.
  - apply piu_zz_qpow_Qeq. apply qeqT_intro. ring.
Qed.

(* tau even closure core (guard constant 3052 = 2 * 1526). *)
Lemma piu_zz_tau_even_core : forall m : nat, (3052 <= m)%nat ->
  QleT' (piu_zz_c2fac (2 * m)%nat * piu_zz_qpow piu_zz_lam_u (2 * m)%nat
         * piu_zz_qpow piu_zz_rho_u (2 * m)%nat)
        (piu_zz_qpow (1 # 6)%Q (2 * m)%nat).
Proof.
  intros m Hm.
  destruct (piu_zz_c2fac_even m ltac:(lia)) as [Ec].
  destruct (piu_zz_tau_pair_eq m) as [Ep].
  destruct (piu_zz_tau_merge_eq m) as [Em].
  destruct (piu_zz_q36 m) as [Eq36].
  assert (Eall : (piu_zz_c2fac (2 * m)%nat * piu_zz_qpow piu_zz_lam_u (2 * m)%nat
                  * piu_zz_qpow piu_zz_rho_u (2 * m)%nat)
                 == (zq 4 * piu_zz_qpow (5116644 # 5120000)%Q m
                     * piu_zz_qpow (1 # 36)%Q m)%Q).
  { rewrite <- (Qmult_assoc (piu_zz_c2fac (2 * m)%nat)
              (piu_zz_qpow piu_zz_lam_u (2 * m)%nat)
              (piu_zz_qpow piu_zz_rho_u (2 * m)%nat)).
    rewrite Ep. rewrite Ec.
    rewrite <- (Qmult_assoc (zq 4) (piu_zz_qpow (1 # 32)%Q m)
                 (piu_zz_qpow (142129 # 160000)%Q m)).
    rewrite Em.
    rewrite <- (Qmult_assoc (zq 4) (piu_zz_qpow (5116644 # 5120000)%Q m)
               (piu_zz_qpow (1 # 36)%Q m)).
    reflexivity. }
  assert (Hs0 : (0 <= (5116644 # 5120000)%Q)%Q)
    by (unfold Qle, Qnum, Qden; cbn; lia).
  assert (Hkle : ((5116644 # 5120000)%Q <= (1525 # 1526)%Q)%Q)
    by (unfold Qle, Qnum, Qden; cbn; lia).
  assert (Hkpos : (0 < (1525 # 1526)%Q)%Q) by (unfold Qlt, Qnum, Qden; cbn; lia).
  assert (Hkunit : ((1525 # 1526)%Q <= 1)%Q)
    by (unfold Qle, Qnum, Qden; cbn; lia).
  assert (Hstep : QleT' (piu_zz_qpow (5116644 # 5120000)%Q m) ((1) # 4)%Q).
  { apply (piu_zz_QleT_trans _ (piu_zz_qpow (1525 # 1526)%Q m)).
    - exact (piu_zz_qpow_mono m (5116644 # 5120000)%Q (1525 # 1526)%Q Hs0 Hkle).
    - apply (piu_zz_QleT_trans _ (piu_zz_qpow (1525 # 1526)%Q (2 * 1526)%nat)).
      + apply (piu_zz_qpow_anti_exp (1525 # 1526)%Q (2 * 1526)%nat m Hkpos Hkunit).
        lia.
      + apply (piu_zz_QleT_trans _ (piu_zz_qpow ((1) # 2)%Q 2)).
         * apply (piu_zz_geo_1526 2).
        * apply (piu_zz_QleT_eq_r (piu_zz_qpow (1 # 2)%Q 2)
                   (piu_zz_qpow (1 # 2)%Q 2) ((1) # 4)%Q).
          -- apply piu_zz_qpow_half2.
          -- apply piu_zz_QleT_refl. }
  assert (Hb1 : QleT' (zq 4 * piu_zz_qpow (5116644 # 5120000)%Q m) (1 # 1)%Q).
  { apply (piu_zz_QleT_trans _ (zq 4 * ((1) # 4)%Q)%Q).
    - apply qleT_intro. apply Qmult_le_compat_nonneg.
      + split; [unfold zq, Qle, Qnum, Qden; cbn; lia | apply Qle_refl].
      + split.
        * destruct (piu_zz_qpow_nonneg m ((5116644) # 5120000)%Q
                    ltac:(unfold Qle, Qnum, Qden; cbn; lia)) as [H1].
          exact H1.
        * destruct Hstep as [Hstep]; exact Hstep.
    - apply (piu_zz_QleT_eq_r (zq 4 * ((1) # 4)%Q) (zq 4 * ((1) # 4)%Q)
               ((1) # 1)%Q).
      + apply qeqT_intro. unfold zq. ring.
      + apply piu_zz_QleT_refl. }
  assert (Hfin : QleT' ((1 # 1)%Q * piu_zz_qpow (1 # 36)%Q m)
                   (piu_zz_qpow (1 # 6)%Q (2 * m)%nat)).
  { apply (piu_zz_QleT_eq_r ((1 # 1)%Q * piu_zz_qpow (1 # 36)%Q m)
             ((1 # 1)%Q * piu_zz_qpow (1 # 36)%Q m)
             (piu_zz_qpow (1 # 6)%Q (2 * m)%nat)).
    - apply (piu_zz_QeqT_trans ((1 # 1)%Q * piu_zz_qpow (1 # 36)%Q m)
               (piu_zz_qpow (1 # 36)%Q m) (piu_zz_qpow (1 # 6)%Q (2 * m)%nat)).
      + apply qeqT_intro. ring.
      + apply piu_zz_QeqT_sym. exact (piu_zz_q36 m).
    - apply piu_zz_QleT_refl. }
  apply (piu_zz_QleT_eq_l
           (zq 4 * piu_zz_qpow (5116644 # 5120000)%Q m * piu_zz_qpow (1 # 36)%Q m)
           (piu_zz_c2fac (2 * m)%nat * piu_zz_qpow piu_zz_lam_u (2 * m)%nat
            * piu_zz_qpow piu_zz_rho_u (2 * m)%nat)
           (piu_zz_qpow (1 # 6)%Q (2 * m)%nat)).
  - apply piu_zz_QeqT_sym. apply qeqT_intro. exact Eall.
  - apply (piu_zz_QleT_trans _
             ((1 # 1)%Q * piu_zz_qpow (1 # 36)%Q m)).
    + apply qleT_intro. apply Qmult_le_compat_r.
      * destruct Hb1 as [Hb1]; exact Hb1.
      * destruct (piu_zz_qpow_nonneg m ((1) # 36)%Q
                  ltac:(unfold Qle, Qnum, Qden; cbn; lia)) as [H1].
        exact H1.
    + exact Hfin.
Qed.

(* tau odd pairing/merge. *)
Lemma piu_zz_tau_pair_eq_odd : forall m : nat,
  QeqT (piu_zz_qpow piu_zz_lam_u (2 * m + 1)%nat
        * piu_zz_qpow piu_zz_rho_u (2 * m + 1)%nat)
       ((piu_zz_lam_u * piu_zz_rho_u)%Q * piu_zz_qpow (142129 # 160000)%Q m)%Q.
Proof.
  intros m.
  replace (2 * m + 1)%nat with (S (2 * m))%nat by lia.
  cbn [piu_zz_qpow]. apply qeqT_intro.
  transitivity ((piu_zz_lam_u * piu_zz_rho_u)%Q
                * (piu_zz_qpow piu_zz_lam_u (2 * m)%nat
                   * piu_zz_qpow piu_zz_rho_u (2 * m)%nat))%Q.
  - ring.
  - destruct (piu_zz_tau_pair_eq m) as [Ep]. rewrite Ep. reflexivity.
Qed.

Lemma piu_zz_tau_odd_core : forall m : nat, (4578 <= m)%nat ->
  QleT' (piu_zz_c2fac (2 * m + 1)%nat * piu_zz_qpow piu_zz_lam_u (2 * m + 1)%nat
         * piu_zz_qpow piu_zz_rho_u (2 * m + 1)%nat)
        (piu_zz_qpow (1 # 6)%Q (2 * m + 1)%nat).
Proof.
  intros m Hm.
  assert (Esn : forall X : Q,
            QeqT (piu_zz_qpow X (2 * m + 1)%nat) (X * piu_zz_qpow X (2 * m)%nat)%Q).
  { intros X. replace (2 * m + 1)%nat with (S (2 * m))%nat by lia.
    apply qeqT_intro. cbn [piu_zz_qpow]. ring. }
  destruct (piu_zz_c2fac_odd m) as [Ec].
  destruct (piu_zz_tau_pair_eq m) as [Ep].
  destruct (piu_zz_tau_merge_eq m) as [Em].
  destruct (piu_zz_q36 m) as [Eq36].
  destruct (piu_zz_lamrho_u) as [Elr].
  assert (Eall : (piu_zz_c2fac (2 * m + 1)%nat
                  * piu_zz_qpow piu_zz_lam_u (2 * m + 1)%nat
                  * piu_zz_qpow piu_zz_rho_u (2 * m + 1)%nat)
                 == (((377 # 400)%Q * piu_zz_qpow (5116644 # 5120000)%Q m)
                     * piu_zz_qpow (1 # 36)%Q m)%Q).
  {
    destruct (Esn piu_zz_lam_u) as [E1]. rewrite E1.
    destruct (Esn piu_zz_rho_u) as [E2]. rewrite E2. rewrite Ec.
    transitivity ((piu_zz_lam_u * piu_zz_rho_u)%Q
                  * (piu_zz_qpow (1 # 32)%Q m
                     * (piu_zz_qpow piu_zz_lam_u (2 * m)%nat
                        * piu_zz_qpow piu_zz_rho_u (2 * m)%nat)))%Q.
    - ring.
    - rewrite Ep. rewrite Em. rewrite Elr.
      rewrite <- (Qmult_assoc ((377 # 400)%Q)
                 (piu_zz_qpow (5116644 # 5120000)%Q m)
                 (piu_zz_qpow (1 # 36)%Q m)).
      reflexivity. }
  assert (Hs0 : (0 <= (5116644 # 5120000)%Q)%Q)
    by (unfold Qle, Qnum, Qden; cbn; lia).
  assert (Hkle : ((5116644 # 5120000)%Q <= (1525 # 1526)%Q)%Q)
    by (unfold Qle, Qnum, Qden; cbn; lia).
  assert (Hkpos : (0 < (1525 # 1526)%Q)%Q) by (unfold Qlt, Qnum, Qden; cbn; lia).
  assert (Hkunit : ((1525 # 1526)%Q <= 1)%Q)
    by (unfold Qle, Qnum, Qden; cbn; lia).
  assert (Hstep : QleT' (piu_zz_qpow (5116644 # 5120000)%Q m) ((1) # 8)%Q).
  { apply (piu_zz_QleT_trans _ (piu_zz_qpow (1525 # 1526)%Q m)).
    - exact (piu_zz_qpow_mono m (5116644 # 5120000)%Q (1525 # 1526)%Q Hs0 Hkle).
    - apply (piu_zz_QleT_trans _ (piu_zz_qpow (1525 # 1526)%Q (3 * 1526)%nat)).
      + apply (piu_zz_qpow_anti_exp (1525 # 1526)%Q (3 * 1526)%nat m Hkpos Hkunit).
        lia.
      + apply (piu_zz_QleT_trans _ (piu_zz_qpow ((1) # 2)%Q 3)).
         * apply (piu_zz_geo_1526 3).
        * apply (piu_zz_QleT_eq_r (piu_zz_qpow (1 # 2)%Q 3)
                   (piu_zz_qpow (1 # 2)%Q 3) ((1) # 8)%Q).
          -- apply piu_zz_qpow_half3.
          -- apply piu_zz_QleT_refl. }
  assert (Hb1 : QleT' ((377 # 400)%Q * piu_zz_qpow (5116644 # 5120000)%Q m)
                  (1 # 6)%Q).
  { apply (piu_zz_QleT_trans _ ((377 # 400)%Q * ((1) # 8)%Q)%Q).
    - apply qleT_intro. apply Qmult_le_compat_nonneg.
      + split; [unfold Qle, Qnum, Qden; cbn; lia | apply Qle_refl].
      + split.
        * destruct (piu_zz_qpow_nonneg m ((5116644) # 5120000)%Q
                    ltac:(unfold Qle, Qnum, Qden; cbn; lia)) as [H1].
          exact H1.
        * destruct Hstep as [Hstep]; exact Hstep.
    - apply (piu_zz_QleT_trans ((377 # 400)%Q * ((1) # 8)%Q)
               ((377) # 3200)%Q (1 # 6)%Q).
      + apply (piu_zz_QleT_eq_r ((377 # 400)%Q * ((1) # 8)%Q)
                 ((377 # 400)%Q * ((1) # 8)%Q) ((377) # 3200)%Q).
        * apply qeqT_intro. ring.
        * apply piu_zz_QleT_refl.
      + apply qleT_intro. unfold Qle, Qnum, Qden; cbn; lia. }
  assert (Hfin : QleT' ((1 # 6)%Q * piu_zz_qpow (1 # 36)%Q m)
                   (piu_zz_qpow (1 # 6)%Q (2 * m + 1)%nat)).
  { apply (piu_zz_QleT_eq_r ((1 # 6)%Q * piu_zz_qpow (1 # 36)%Q m)
             ((1 # 6)%Q * piu_zz_qpow (1 # 36)%Q m)
             (piu_zz_qpow (1 # 6)%Q (2 * m + 1)%nat)).
    - apply (piu_zz_QeqT_trans ((1 # 6)%Q * piu_zz_qpow (1 # 36)%Q m)
               ((1 # 6)%Q * piu_zz_qpow (1 # 6)%Q (2 * m)%nat)
               (piu_zz_qpow (1 # 6)%Q (2 * m + 1)%nat)).
      + apply (piu_zz_QeqT_mul_l (1 # 6)%Q (piu_zz_qpow (1 # 36)%Q m)
                 (piu_zz_qpow (1 # 6)%Q (2 * m)%nat)).
        apply (piu_zz_QeqT_sym _ _ (piu_zz_q36 m)).
      + apply (piu_zz_QeqT_sym _ _ (Esn (1 # 6)%Q)).
    - apply piu_zz_QleT_refl. }
  apply (piu_zz_QleT_eq_l
           (((377 # 400)%Q * piu_zz_qpow (5116644 # 5120000)%Q m)
            * piu_zz_qpow (1 # 36)%Q m)
           (piu_zz_c2fac (2 * m + 1)%nat * piu_zz_qpow piu_zz_lam_u (2 * m + 1)%nat
            * piu_zz_qpow piu_zz_rho_u (2 * m + 1)%nat)
           (piu_zz_qpow (1 # 6)%Q (2 * m + 1)%nat)).
  - apply piu_zz_QeqT_sym. apply qeqT_intro. exact Eall.
  - apply (piu_zz_QleT_trans _
             ((1 # 6)%Q * piu_zz_qpow (1 # 36)%Q m)).
    + apply qleT_intro. apply Qmult_le_compat_r.
      * destruct Hb1 as [Hb1]; exact Hb1.
      * destruct (piu_zz_qpow_nonneg m ((1) # 36)%Q
                  ltac:(unfold Qle, Qnum, Qden; cbn; lia)) as [H1].
        exact H1.
    + exact Hfin.
Qed.

(* LOW pairing/merge/both cores. *)
Lemma piu_zz_low_pair_eq : forall m : nat,
  QeqT (piu_zz_qpow piu_zz_lam_l (2 * m)%nat * piu_zz_qpow piu_zz_rho_l (2 * m)%nat)
       (piu_zz_qpow (67765824 # 100000000)%Q m)%Q.
Proof.
  intros m.
  apply (piu_zz_QeqT_trans _
           (piu_zz_qpow (piu_zz_lam_l * piu_zz_rho_l)%Q (2 * m)%nat)).
  - apply piu_zz_qpow_pair.
  - apply (piu_zz_QeqT_trans _
             (piu_zz_qpow ((piu_zz_lam_l * piu_zz_rho_l)%Q
                           * (piu_zz_lam_l * piu_zz_rho_l)%Q) m)).
    + apply piu_zz_qpow_sq.
    + apply piu_zz_qpow_Qeq. apply qeqT_intro.
      unfold piu_zz_lam_l, piu_zz_rho_l. ring.
Qed.

Lemma piu_zz_c2fac_nonneg : forall n : nat, QleT' 0%Q (piu_zz_c2fac n).
Proof.
  intros n. apply qleT_intro. destruct n as [|k].
  - unfold piu_zz_c2fac, piu_zz_fl, Qle, Qnum, Qden.
    cbn [Nat.div Nat.sub Nat.pow Z.of_nat]. lia.
  - destruct (piu_zz_fl_ge2 (S k) ltac:(lia)) as [Hf].
    apply (proj1 (Nat.leb_le 2 (piu_zz_fl (S k)))) in Hf.
    unfold piu_zz_c2fac, Qle, Qnum, Qden. cbn [Qnum Qden]. lia.
Qed.

Lemma piu_zz_zL_nonneg : forall n : nat, QleT' 0%Q (zq (zz_L n)).
Proof.
  intros n. apply qleT_intro. unfold zq, zz_L.
  assert (Ha : forall K : nat, (0 <= zz_lcm_range K)%Z).
  { intro K. induction K as [|i IH].
    - cbn [zz_lcm_range]. lia.
    - cbn [zz_lcm_range]. exact (Z.lcm_nonneg _ _). }
  assert (Hb : (0 < zz_Phi n)%Z)
    by (unfold zz_Phi; apply (proj1 (Z.ltb_lt 0 (zz_prodf n (2 * n)%nat)));
        apply zz_prodf_pos).
  assert (Hz : (0 <= Z.div (zz_lcm_range (4 * n)%nat) (zz_Phi n))%Z)
    by (apply Z.div_pos; [apply Ha | exact Hb]).
  unfold Qle, Qnum, Qden. cbn [Qnum Qden]. lia.
Qed.

Lemma piu_zz_chain_neg : forall (n : nat) (u : Q),
  (0 <= piu_zz_c2fac n * zq (zz_L n))%Q -> (u < 0)%Q ->
  (0 < piu_zz_qpow (1 # 6)%Q n)%Q ->
  QleT' (piu_zz_c2fac n * zq (zz_L n) * u)%Q (piu_zz_qpow (1 # 6)%Q n).
Proof.
  intros n u Hp Hu Ht.
  apply qleT_intro.
  apply (Qlt_le_weak (piu_zz_c2fac n * zq (zz_L n) * u)
           (piu_zz_qpow (1 # 6)%Q n)).
  apply (Qle_lt_trans (piu_zz_c2fac n * zq (zz_L n) * u) 0%Q
           (piu_zz_qpow (1 # 6)%Q n)).
  - rewrite (Qmult_comm (piu_zz_c2fac n * zq (zz_L n)) u).
    apply (Qle_trans (u * (piu_zz_c2fac n * zq (zz_L n)))%Q
             (0%Q * (piu_zz_c2fac n * zq (zz_L n)))%Q 0%Q).
    + apply Qmult_le_compat_r.
      * apply (Qlt_le_weak u 0%Q Hu).
      * exact Hp.
    + assert (Hr0 : (0%Q * (piu_zz_c2fac n * zq (zz_L n)))%Q == 0%Q) by ring.
      rewrite Hr0. apply Qle_refl.
  - exact Ht.
Qed.

Lemma piu_zz_low_even_core : forall m : nat,
  QleT' (piu_zz_qpow (1 # 40)%Q (2 * m)%nat)
        (piu_zz_c2fac (2 * m)%nat * piu_zz_qpow piu_zz_lam_l (2 * m)%nat
         * piu_zz_qpow piu_zz_rho_l (2 * m)%nat).
Proof.
  intros m. destruct (Nat.eq_dec m 0) as [Hm0 | Hmne].
  - subst m. apply qleT_intro.
    replace (2 * 0)%nat with 0%nat by lia.
    cbn [piu_zz_qpow].
    unfold piu_zz_c2fac, piu_zz_fl, Qle, Qnum, Qden, Qmult.
    cbn. lia.
  - destruct (piu_zz_c2fac_even m ltac:(lia)) as [Ec].
    destruct (piu_zz_low_pair_eq m) as [Ep].
    destruct (piu_zz_low_merge_eq m) as [Em].
    destruct (piu_zz_q40 m) as [Eq40].
    assert (Eall : (piu_zz_c2fac (2 * m)%nat * piu_zz_qpow piu_zz_lam_l (2 * m)%nat
                    * piu_zz_qpow piu_zz_rho_l (2 * m)%nat)
                   == (zq 4 * piu_zz_qpow (67765824 # 3200000000)%Q m)%Q).
    { rewrite <- (Qmult_assoc (piu_zz_c2fac (2 * m)%nat)
                 (piu_zz_qpow piu_zz_lam_l (2 * m)%nat)
                 (piu_zz_qpow piu_zz_rho_l (2 * m)%nat)).
      rewrite Ep. rewrite Ec.
      rewrite <- (Qmult_assoc (zq 4) (piu_zz_qpow (1 # 32)%Q m)
                   (piu_zz_qpow (67765824 # 100000000)%Q m)).
      rewrite Em. reflexivity. }
    assert (Hmono : QleT' (piu_zz_qpow (1 # 1600)%Q m)
                      (piu_zz_qpow (67765824 # 3200000000)%Q m)).
    { apply (piu_zz_qpow_mono m ((1) # 1600)%Q ((67765824) # 3200000000)%Q);
        unfold Qle, Qnum, Qden; cbn; lia. }
    apply (piu_zz_QleT_eq_r (piu_zz_qpow (1 # 40)%Q (2 * m)%nat)
             (zq 4 * piu_zz_qpow (67765824 # 3200000000)%Q m)
             (piu_zz_c2fac (2 * m)%nat * piu_zz_qpow piu_zz_lam_l (2 * m)%nat
              * piu_zz_qpow piu_zz_rho_l (2 * m)%nat)).
    + apply piu_zz_QeqT_sym. apply qeqT_intro. exact Eall.
    + apply (piu_zz_QleT_eq_l (piu_zz_qpow (1 # 1600)%Q m)
               (piu_zz_qpow (1 # 40)%Q (2 * m)%nat)
               (zq 4 * piu_zz_qpow (67765824 # 3200000000)%Q m)).
      * apply piu_zz_QeqT_sym. apply piu_zz_q40.
      * apply (piu_zz_QleT_trans (piu_zz_qpow (1 # 1600)%Q m)
                 (piu_zz_qpow (67765824 # 3200000000)%Q m)
                 (zq 4 * piu_zz_qpow (67765824 # 3200000000)%Q m)).
        -- exact Hmono.
        -- apply (piu_zz_QleT_eq_l ((1 # 1)%Q * piu_zz_qpow (67765824 # 3200000000)%Q m)
                   (piu_zz_qpow (67765824 # 3200000000)%Q m)
                   (zq 4 * piu_zz_qpow (67765824 # 3200000000)%Q m)).
          ++ apply qeqT_intro. ring.
          ++ apply qleT_intro. apply Qmult_le_compat_r.
             ** unfold Qle, Qnum, Qden; cbn; lia.
             ** destruct (piu_zz_qpow_nonneg m ((67765824) # 3200000000)%Q
                          ltac:(unfold Qle, Qnum, Qden; cbn; lia)) as [H1].
                exact H1.
Qed.

Lemma piu_zz_low_odd_core : forall m : nat,
  QleT' (piu_zz_qpow (1 # 40)%Q (2 * m + 1)%nat)
        (piu_zz_c2fac (2 * m + 1)%nat * piu_zz_qpow piu_zz_lam_l (2 * m + 1)%nat
         * piu_zz_qpow piu_zz_rho_l (2 * m + 1)%nat).
Proof.
  intros m.
  assert (Esn : forall X : Q,
            QeqT (piu_zz_qpow X (2 * m + 1)%nat) (X * piu_zz_qpow X (2 * m)%nat)%Q).
  { intros X. replace (2 * m + 1)%nat with (S (2 * m))%nat by lia.
    apply qeqT_intro. cbn [piu_zz_qpow]. ring. }
  destruct (piu_zz_c2fac_odd m) as [Ec].
  destruct (piu_zz_low_pair_eq m) as [Ep].
  destruct (piu_zz_low_merge_eq m) as [Em].
  destruct (piu_zz_q40 m) as [Eq40].
  assert (Elr : QeqT (piu_zz_lam_l * piu_zz_rho_l) (8232 # 10000)%Q).
  { apply qeqT_intro. unfold piu_zz_lam_l, piu_zz_rho_l. ring. }
  assert (Eall : (piu_zz_c2fac (2 * m + 1)%nat
                  * piu_zz_qpow piu_zz_lam_l (2 * m + 1)%nat
                  * piu_zz_qpow piu_zz_rho_l (2 * m + 1)%nat)
                 == ((8232 # 10000)%Q * piu_zz_qpow (67765824 # 3200000000)%Q m)%Q).
  {
    destruct (Esn piu_zz_lam_l) as [E1]. rewrite E1.
    destruct (Esn piu_zz_rho_l) as [E2]. rewrite E2. rewrite Ec.
    transitivity ((piu_zz_lam_l * piu_zz_rho_l)%Q
                  * (piu_zz_qpow (1 # 32)%Q m
                     * (piu_zz_qpow piu_zz_lam_l (2 * m)%nat
                        * piu_zz_qpow piu_zz_rho_l (2 * m)%nat)))%Q.
    - ring.
    - rewrite Ep. destruct Elr as [Elr']. rewrite Elr'. rewrite Em. reflexivity. }
  apply (piu_zz_QleT_eq_l ((1 # 40)%Q * piu_zz_qpow (1 # 1600)%Q m)
           (piu_zz_qpow (1 # 40)%Q (2 * m + 1)%nat)
           (piu_zz_c2fac (2 * m + 1)%nat * piu_zz_qpow piu_zz_lam_l (2 * m + 1)%nat
            * piu_zz_qpow piu_zz_rho_l (2 * m + 1)%nat)).
  - apply piu_zz_QeqT_sym.
    apply (piu_zz_QeqT_trans (piu_zz_qpow (1 # 40)%Q (2 * m + 1)%nat)
             ((1 # 40)%Q * piu_zz_qpow (1 # 40)%Q (2 * m)%nat)
             ((1 # 40)%Q * piu_zz_qpow (1 # 1600)%Q m)).
    + exact (Esn (1 # 40)%Q).
    + apply qeqT_intro.
      destruct (piu_zz_q40 m) as [H40]. rewrite H40. reflexivity.
  - apply (piu_zz_QleT_eq_r ((1 # 40)%Q * piu_zz_qpow (1 # 1600)%Q m)
             ((8232 # 10000)%Q * piu_zz_qpow (67765824 # 3200000000)%Q m)
             (piu_zz_c2fac (2 * m + 1)%nat * piu_zz_qpow piu_zz_lam_l (2 * m + 1)%nat
              * piu_zz_qpow piu_zz_rho_l (2 * m + 1)%nat)).
    + apply piu_zz_QeqT_sym. apply qeqT_intro. exact Eall.
    + apply (piu_zz_QleT_trans ((1 # 40)%Q * piu_zz_qpow (1 # 1600)%Q m)
               ((1 # 40)%Q * piu_zz_qpow (67765824 # 3200000000)%Q m)
               ((8232 # 10000)%Q * piu_zz_qpow (67765824 # 3200000000)%Q m)).
      * apply qleT_intro. apply Qmult_le_compat_nonneg.
        -- split; [unfold Qle, Qnum, Qden; cbn; lia | apply Qle_refl].
        -- split.
           ++ destruct (piu_zz_qpow_nonneg m ((1) # 1600)%Q
                        ltac:(unfold Qle, Qnum, Qden; cbn; lia)) as [H1].
              exact H1.
           ++ apply (piu_zz_qpow_mono m ((1) # 1600)%Q ((67765824) # 3200000000)%Q);
                unfold Qle, Qnum, Qden; cbn; lia.
      * apply qleT_intro. apply Qmult_le_compat_nonneg.
        -- split; unfold Qle, Qnum, Qden; cbn; lia.
        -- split.
           ++ destruct (piu_zz_qpow_nonneg m ((67765824) # 3200000000)%Q
                        ltac:(unfold Qle, Qnum, Qden; cbn; lia)) as [H1].
              exact H1.
           ++ apply Qle_refl.
Qed.

(* ================================================================== *)
(* Section D. The two rate slots (the only external inputs of this       *)
(* module; rate-shaped minimal forms, pointwise decidable).  Literature  *)
(* anchor: lim log Phi_n / n = pi/(2*sqrt(3)) - ln(3*sqrt(3)/4) =        *)
(* 0.64527561... (Zeilberger-Zudilin arXiv:1912.06345, display (10))     *)
(* together with PNT (psi(x) ~ x, hence lim log lcm(1..4n)/n = 4) gives  *)
(* lim L_n^(1/n) = exp(3.35472...) = 28.6315..., so 28 < 28.6315 < 29.   *)
(* Carrier note: both slots are sigT-carried (Set); they are Section-    *)
(* parameterized and surface as explicit universal parameters at section *)
(* exit, never as global unclosed positions; lam_u = 29 is justified by  *)
(* the slot content itself (the sampled truth values up_ok = false at    *)
(* n = 256, 512, 1024 place the threshold beyond the sample band).       *)
(* Shared-slot note: HLn_rate_up is the single upper-rate slot for the   *)
(* magnitude zq(zz_L n); downstream consumers require this module and    *)
(* reuse the slot instead of restating it.                               *)
(* ================================================================== *)

Hypothesis HLn_rate_up : { N0 : nat & forall n : nat, (N0 <= n)%nat ->
  QleT' (zq (zz_L n)) (piu_zz_qpow piu_zz_lam_u n) }.
Hypothesis HLn_rate_lo : { N0 : nat & forall n : nat, (N0 <= n)%nat ->
  QleT' (piu_zz_qpow piu_zz_lam_l n) (zq (zz_L n)) }.

(* ================================================================== *)
(* Section E. Carrier face: eventual envelopes and the Set-level         *)
(* even/odd decision                                                     *)
(* ================================================================== *)

Definition piu_zz_eventual_le (r : Q) (mag : nat -> Q) : Set :=
  { N : nat & forall n : nat, (N <= n)%nat ->
      QleT' (mag n) (piu_zz_qpow r n) }.
Definition piu_zz_eventual_ge (r : Q) (mag : nat -> Q) : Set :=
  { N : nat & forall n : nat, (N <= n)%nat ->
      QleT' (piu_zz_qpow r n) (mag n) }.

(* Set-level even/odd decision (the Prop-level Even_or_Odd form cannot   *)
(* target a Set goal; carried here, hypothesis-free).                    *)
Lemma piu_zz_even_odd_sig : forall n : nat,
  { m : nat & (n = 2 * m)%nat } + { m : nat & (n = 2 * m + 1)%nat }.
Proof.
  intros n. induction n as [|k IH].
  - left. exists 0%nat. reflexivity.
  - destruct IH as [[m Hm] | [m Hm]].
    + right. exists m. rewrite Hm. lia.
    + left. exists (S m). rewrite Hm. lia.
Qed.

(* ================================================================== *)
(* Section F. Main deliverables: the tau face, the LOW face, and         *)
(* asymptotic non-vanishing (mag is abstract; all outputs hold for every *)
(* mag : nat -> Q; the guard is N0 <= n with the constant piu_zz_n0zz    *)
(* inside the witness)                                                   *)
(* ================================================================== *)

Theorem piu_zz_tau_face (mag : nat -> Q)
  (Hcage : piu_zz_eventual_le piu_zz_rho_u mag) :
  { N0 : nat & forall n : nat, (N0 <= n)%nat ->
    QleT' (piu_zz_c2fac n * zq (zz_L n) * mag n)%Q
          (piu_zz_qpow (1 # 6)%Q n) }.
Proof.
  destruct HLn_rate_up as [Nu Hu]. destruct Hcage as [Nc Hc].
  exists (Nat.max piu_zz_n0zz (Nat.max Nu Nc)).
  intros n Hn. apply Nat.max_lub_iff in Hn. destruct Hn as [Hn1 Hn2].
  apply Nat.max_lub_iff in Hn2. destruct Hn2 as [Hn2 Hn3].
  unfold piu_zz_n0zz in Hn1.
  assert (HL0 := piu_zz_zL_nonneg n).
  destruct HL0 as [HL0].
  assert (Hrn0 : QleT' 0%Q (piu_zz_qpow piu_zz_rho_u n))
    by (apply (piu_zz_qpow_nonneg n piu_zz_rho_u);
        unfold piu_zz_rho_u, Qle, Qnum, Qden; cbn; lia).
  destruct Hrn0 as [Hrn].
  destruct (Hc n Hn3) as [Hc'].
  apply (piu_zz_QleT_trans
           (piu_zz_c2fac n * zq (zz_L n) * mag n)%Q
           (piu_zz_c2fac n * zq (zz_L n) * piu_zz_qpow piu_zz_rho_u n)%Q
           (piu_zz_qpow (1 # 6)%Q n)).
  - apply qleT_intro.
    rewrite (Qmult_comm (piu_zz_c2fac n * zq (zz_L n)) (mag n)).
    rewrite (Qmult_comm (piu_zz_c2fac n * zq (zz_L n))
              (piu_zz_qpow piu_zz_rho_u n)).
    apply Qmult_le_compat_r.
    + exact Hc'.
    + apply Qmult_le_0_compat;
        [destruct (piu_zz_c2fac_nonneg n) as [H1]; exact H1 | exact HL0].
  - destruct (piu_zz_even_odd_sig n) as [[m Hm] | [m Hm]]; subst n.
    + apply (piu_zz_QleT_trans
               (piu_zz_c2fac (2 * m)%nat * zq (zz_L (2 * m)%nat)
                * piu_zz_qpow piu_zz_rho_u (2 * m)%nat)
               (piu_zz_c2fac (2 * m)%nat * piu_zz_qpow piu_zz_lam_u (2 * m)%nat
                * piu_zz_qpow piu_zz_rho_u (2 * m)%nat)
               (piu_zz_qpow (1 # 6)%Q (2 * m)%nat)).
      * apply piu_zz_mul3_mono.
        -- apply piu_zz_QleT_refl.
        -- apply Hu. exact Hn2.
        -- apply piu_zz_QleT_refl.
        -- destruct (piu_zz_c2fac_nonneg (2 * m)%nat) as [H1]. exact H1.
        -- exact HL0.
        -- exact Hrn.
      * apply piu_zz_tau_even_core. lia.
    + apply (piu_zz_QleT_trans
               (piu_zz_c2fac (2 * m + 1)%nat * zq (zz_L (2 * m + 1)%nat)
                * piu_zz_qpow piu_zz_rho_u (2 * m + 1)%nat)
               (piu_zz_c2fac (2 * m + 1)%nat * piu_zz_qpow piu_zz_lam_u (2 * m + 1)%nat
                * piu_zz_qpow piu_zz_rho_u (2 * m + 1)%nat)
               (piu_zz_qpow (1 # 6)%Q (2 * m + 1)%nat)).
      * apply piu_zz_mul3_mono.
        -- apply piu_zz_QleT_refl.
        -- apply Hu. exact Hn2.
        -- apply piu_zz_QleT_refl.
        -- destruct (piu_zz_c2fac_nonneg (2 * m + 1)%nat) as [H1]. exact H1.
        -- exact HL0.
        -- exact Hrn.
      * apply piu_zz_tau_odd_core. lia.
Qed.

Theorem piu_zz_low_face (mag : nat -> Q)
  (Hcage : piu_zz_eventual_ge piu_zz_rho_l mag) :
  { N0 : nat & forall n : nat, (N0 <= n)%nat ->
    QleT' (piu_zz_qpow (1 # 40)%Q n)
          (piu_zz_c2fac n * zq (zz_L n) * mag n)%Q }.
Proof.
  destruct HLn_rate_lo as [Nl Hl]. destruct Hcage as [Nc Hc].
  exists (Nat.max Nl Nc).
  intros n Hn. apply Nat.max_lub_iff in Hn. destruct Hn as [Hnl Hnc].
  destruct (piu_zz_even_odd_sig n) as [[m Hm] | [m Hm]]; subst n.
  - apply (piu_zz_QleT_trans (piu_zz_qpow (1 # 40)%Q (2 * m)%nat)
             (piu_zz_c2fac (2 * m)%nat * piu_zz_qpow piu_zz_lam_l (2 * m)%nat
              * piu_zz_qpow piu_zz_rho_l (2 * m)%nat)
             (piu_zz_c2fac (2 * m)%nat * zq (zz_L (2 * m)%nat) * mag (2 * m)%nat)).
    + apply piu_zz_low_even_core.
    + apply piu_zz_mul3_mono.
      * apply piu_zz_QleT_refl.
      * apply Hl. exact Hnl.
      * apply Hc. exact Hnc.
      * destruct (piu_zz_c2fac_nonneg (2 * m)%nat) as [H1]. exact H1.
      * destruct (piu_zz_qpow_nonneg (2 * m) piu_zz_lam_l
                   ltac:(unfold piu_zz_lam_l, Qle, Qnum, Qden; cbn; lia)) as [H1].
        exact H1.
      * destruct (piu_zz_qpow_nonneg (2 * m) piu_zz_rho_l
                   ltac:(unfold piu_zz_rho_l, Qle, Qnum, Qden; cbn; lia)) as [H1].
        exact H1.
  - apply (piu_zz_QleT_trans (piu_zz_qpow (1 # 40)%Q (2 * m + 1)%nat)
             (piu_zz_c2fac (2 * m + 1)%nat * piu_zz_qpow piu_zz_lam_l (2 * m + 1)%nat
              * piu_zz_qpow piu_zz_rho_l (2 * m + 1)%nat)
             (piu_zz_c2fac (2 * m + 1)%nat * zq (zz_L (2 * m + 1)%nat)
              * mag (2 * m + 1)%nat)).
    + apply piu_zz_low_odd_core.
    + apply piu_zz_mul3_mono.
      * apply piu_zz_QleT_refl.
      * apply Hl. exact Hnl.
      * apply Hc. exact Hnc.
      * destruct (piu_zz_c2fac_nonneg (2 * m + 1)%nat) as [H1]. exact H1.
      * destruct (piu_zz_qpow_nonneg (2 * m + 1) piu_zz_lam_l
                   ltac:(unfold piu_zz_lam_l, Qle, Qnum, Qden; cbn; lia)) as [H1].
        exact H1.
      * destruct (piu_zz_qpow_nonneg (2 * m + 1) piu_zz_rho_l
                   ltac:(unfold piu_zz_rho_l, Qle, Qnum, Qden; cbn; lia)) as [H1].
        exact H1.
Qed.

Theorem piu_zz_wq_pos (mag : nat -> Q)
  (Hcage : piu_zz_eventual_ge piu_zz_rho_l mag) :
  { N0 : nat & forall n : nat, (N0 <= n)%nat ->
    QneqT 0%Q (piu_zz_c2fac n * zq (zz_L n) * mag n)%Q }.
Proof.
  destruct (piu_zz_low_face mag Hcage) as [N0 Hlow].
  exists N0. intros n Hn. destruct (Hlow n Hn) as [Hle].
  apply qneqT_intro. intro Heq.
  assert (Hlt : (0 < piu_zz_c2fac n * zq (zz_L n) * mag n)%Q).
  { apply (Qlt_le_trans 0%Q (piu_zz_qpow (1 # 40)%Q n)
             (piu_zz_c2fac n * zq (zz_L n) * mag n)).
    - destruct (piu_zz_qpow_pos n ((1) # 40)%Q
          ltac:(unfold Qlt, Qnum, Qden; cbn; lia)) as [Ht40].
      exact Ht40.
    - exact Hle. }
  rewrite <- Heq in Hlt.
  unfold Qlt, Qnum, Qden in Hlt. cbn in Hlt. lia.
Qed.

(* ================================================================== *)
(* Section V. Sample band (frozen truth values) and the literal-value    *)
(* chains for large sample points                                        *)
(* ================================================================== *)

Definition piu_zz_up_ok (n : nat) : bool :=
  Qle_bool (zq (zz_L n)) (piu_zz_qpow piu_zz_lam_u n).
Definition piu_zz_lo_ok (n : nat) : bool :=
  Qle_bool (piu_zz_qpow piu_zz_lam_l n) (zq (zz_L n)).

(* Evaluated truth values of the sample band: up_ok is false at          *)
(* n = 8, 16, 32, 128, 256, 512, 1024, while lo_ok is true at the same   *)
(* points; the threshold N0 of the rate slot lies beyond this band, so   *)
(* the empty upper-side sampling is recorded here rather than adjusted   *)
(* away.                                                                 *)

(* ---------------------------------------------------------------- *)
(* Literal-value chains for large sample points: segment decompositions  *)
(* of zz_lcm_range and zz_prodf.  Verifying each literal lemma costs one *)
(* multiply/divide on a normalized integer or one fixed-width segment    *)
(* iteration; each literal proves itself from the computation equalities *)
(* segment by segment, leaving one boolean comparison at the end.        *)
(* ---------------------------------------------------------------- *)

Fixpoint piu_zz_zlcm_seg (lo len : nat) {struct len} : Z :=
  match len with
  | 0%nat => 1%Z
  | S l => Z.lcm (piu_zz_zlcm_seg lo l) (Z.of_nat (S (lo + l))%nat)
  end.

Lemma piu_zz_zlcm_range_nonneg : forall K : nat,
  BoolTrueT (Z.leb 0 (zz_lcm_range K)).
Proof.
  intros K. apply boolTrueT_intro.
  induction K as [|K' IH].
  - cbn [zz_lcm_range]. reflexivity.
  - cbn [zz_lcm_range]. apply (proj2 (Z.leb_le _ _)). apply Z.lcm_nonneg.
Qed.

Lemma piu_zz_zlcm_one_r : forall z : Z, (0 <= z)%Z -> Bid Z (Z.lcm z 1%Z) z.
Proof.
  intros z Hz. apply Bid_intro. rewrite Z.lcm_1_r. apply Z.abs_eq. exact Hz.
Qed.

Lemma piu_zz_zlcm_range_seg : forall k len : nat,
  Bid Z (zz_lcm_range (k + len)%nat)
        (Z.lcm (zz_lcm_range k) (piu_zz_zlcm_seg k len)).
Proof.
  intros k len. apply Bid_intro.
  induction len as [|l IH].
  - cbn [piu_zz_zlcm_seg]. rewrite Nat.add_0_r.
    destruct (piu_zz_zlcm_range_nonneg k) as [Hk].
    apply (proj1 (Z.leb_le 0 (zz_lcm_range k))) in Hk.
    symmetry. exact (Bid_elim Z (Z.lcm (zz_lcm_range k) 1%Z) (zz_lcm_range k)
                       (piu_zz_zlcm_one_r (zz_lcm_range k) Hk)).
  - replace (k + S l)%nat with (S (k + l))%nat by lia.
    cbn [zz_lcm_range piu_zz_zlcm_seg]. rewrite IH.
    symmetry. apply Z.lcm_assoc.
Qed.

Fixpoint piu_zz_zprod_seg (n lo len : nat) {struct len} : Z :=
  match len with
  | 0%nat => 1%Z
  | S l =>
      piu_zz_zprod_seg n lo l
      * (if zz_in_Pn n (S (lo + l))%nat then Z.of_nat (S (lo + l))%nat else 1%Z)
  end.

Lemma piu_zz_zprod_merge : forall n x y : nat,
  Bid Z (zz_prodf n (x + y)%nat) (zz_prodf n x * piu_zz_zprod_seg n x y).
Proof.
  intros n x y. apply Bid_intro.
  induction y as [|c IH].
  - cbn [piu_zz_zprod_seg]. rewrite Nat.add_0_r, Z.mul_1_r. reflexivity.
  - replace (x + S c)%nat with (S (x + c))%nat by lia.
    cbn [zz_prodf piu_zz_zprod_seg]. rewrite IH.
    destruct (zz_in_Pn n (S (x + c))%nat).
    + symmetry. apply Z.mul_assoc.
    + rewrite Z.mul_1_r. reflexivity.
Qed.

(* Trial-division hit: when a divisor e within range divides k,          *)
(* zz_nodiv_upto decides false.                                          *)
Lemma piu_zz_zofnat_ltb2 : forall m : nat, (2 <= m)%nat ->
  Bid bool (Z.ltb (Z.of_nat m) 2) false.
Proof. intros m Hm. apply Bid_intro. apply Z.ltb_ge. lia. Qed.

Lemma piu_zz_nodiv_upto_hit : forall (k : Z) (d e : nat),
  (2 <= e)%nat -> (e <= d)%nat ->
  (k mod Z.of_nat e)%Z = 0%Z ->
  Bid bool (zz_nodiv_upto k d) false.
Proof.
  intros k d e H2 Hle Hmod. apply Bid_intro.
  induction d as [|d' IH].
  - exfalso. lia.
  - assert (Hg : Z.ltb (Z.of_nat (S d')) 2 = false) by (apply Z.ltb_ge; lia).
    cbn [zz_nodiv_upto]. rewrite Hg.
    destruct (Nat.eq_dec e (S d')) as [Heq | Hne].
    + subst e. rewrite Hmod. reflexivity.
    + assert (Hle' : (e <= d')%nat) by lia.
      rewrite (IH Hle').
      destruct (Z.eqb (k mod Z.of_nat (S d')) 0); reflexivity.
Qed.

(* zz_lcm_range literal chain: the 512 baseline and the 1024/2048/4096   *)
(* segment merges.                                                       *)
Definition piu_zz_lit_lcm_512 : Z := 37502641566909080909774372402973685284974612296925670251719288153975177600052224658419106726814633548114580543484744358444505293773294084252491062491589656945636456083649455529431070527198260042812115280192232693996980672000%Z.
Lemma piu_zz_lcmr_512 : Bid Z (zz_lcm_range 512) piu_zz_lit_lcm_512.
Proof. apply Bid_intro. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_lcmseg_512_512 : Z := 15161806181366890704755537519628428221282838501257142250824360639698299050776571382489681778825684381429314058890905101687022024744606800532531764952734582389201393752832486383043169059475949454418063248428056646723694341952991408637386677631205400831455008554143754794994126167401137152222379676492247471515691285702536834646805381995650206229354446213284302569283840180834930263739794772017863585682362821412785936104792844891075228278568320000%Z.
Lemma piu_zz_lcmseg_512_512 : Bid Z (piu_zz_zlcm_seg 512 512) piu_zz_lit_lcmseg_512_512.
Proof. apply Bid_intro. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_lcm_1024 : Z := 15161806181366890704755537519628428221282838501257142250824360639698299050776571382489681778825684381429314058890905101687022024744606800532531764952734582389201393752832486383043169059475949454418063248428056646723694341952991408637386677631205400831455008554143754794994126167401137152222379676492247471515691285702536834646805381995650206229354446213284302569283840180834930263739794772017863585682362821412785936104792844891075228278568320000%Z.
Lemma piu_zz_lcmr_1024 : Bid Z (zz_lcm_range 1024) piu_zz_lit_lcm_1024.
Proof.
  apply Bid_intro.
  replace 1024%nat with (512 + 512)%nat by lia.
  pose proof (Bid_elim Z (zz_lcm_range (512 + 512)%nat)
                (Z.lcm (zz_lcm_range 512) (piu_zz_zlcm_seg 512 512))
                (piu_zz_zlcm_range_seg 512 512)) as Hs.
  pose proof (Bid_elim Z (zz_lcm_range 512) piu_zz_lit_lcm_512 piu_zz_lcmr_512) as H1.
  pose proof (Bid_elim Z (piu_zz_zlcm_seg 512 512) piu_zz_lit_lcmseg_512_512
                piu_zz_lcmseg_512_512) as H2.
  rewrite Hs, H1, H2.
  vm_compute. reflexivity.
Qed.

Definition piu_zz_lit_lcmseg_1024_1024 : Z := 20591953221176029912065848883808743401938953974014254537658744318254458241899705686371760507721376952232041902698117643280246024072164894629410126914658512554389865666743223280511943175030355269218674185776403068973029211588501999878119266063164313169778293938522228862495231753667229602303898459702537377893101866470303824280752528437009109012601467993814743071065478560255854516319174739158421224152048481946665821119656661287994438368148294903214822604900483351709160774817653653257742944598803657723538937637013730136488226555560677903403803958055598674481339415054538859296661358768579464651725929477210769416560674308771428943859968917656640318808248101864574519691909094949018864513281412019224917841768142327436578093184142649070684643493518379582291447547053388901688986757901078174223933970334898454126055046929101300469699420821890261913274691652885600434442253193938571520000%Z.
Lemma piu_zz_lcmseg_1024_1024 : Bid Z (piu_zz_zlcm_seg 1024 1024) piu_zz_lit_lcmseg_1024_1024.
Proof. apply Bid_intro. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_lcm_2048 : Z := 20591953221176029912065848883808743401938953974014254537658744318254458241899705686371760507721376952232041902698117643280246024072164894629410126914658512554389865666743223280511943175030355269218674185776403068973029211588501999878119266063164313169778293938522228862495231753667229602303898459702537377893101866470303824280752528437009109012601467993814743071065478560255854516319174739158421224152048481946665821119656661287994438368148294903214822604900483351709160774817653653257742944598803657723538937637013730136488226555560677903403803958055598674481339415054538859296661358768579464651725929477210769416560674308771428943859968917656640318808248101864574519691909094949018864513281412019224917841768142327436578093184142649070684643493518379582291447547053388901688986757901078174223933970334898454126055046929101300469699420821890261913274691652885600434442253193938571520000%Z.
Lemma piu_zz_lcmr_2048 : Bid Z (zz_lcm_range 2048) piu_zz_lit_lcm_2048.
Proof.
  apply Bid_intro.
  replace 2048%nat with (1024 + 1024)%nat by lia.
  pose proof (Bid_elim Z (zz_lcm_range (1024 + 1024)%nat)
                (Z.lcm (zz_lcm_range 1024) (piu_zz_zlcm_seg 1024 1024))
                (piu_zz_zlcm_range_seg 1024 1024)) as Hs.
  pose proof (Bid_elim Z (zz_lcm_range 1024) piu_zz_lit_lcm_1024 piu_zz_lcmr_1024) as H1.
  pose proof (Bid_elim Z (piu_zz_zlcm_seg 1024 1024) piu_zz_lit_lcmseg_1024_1024
                piu_zz_lcmseg_1024_1024) as H2.
  rewrite Hs, H1, H2.
  vm_compute. reflexivity.
Qed.

Definition piu_zz_lit_lcmseg_2048_2048 : Z := 30775068816701134298207426969956249464889492250759610008953942871958345023607415651718561640076862588289151161014914885838383595000589437531779091217718444413042260933800586775731372356680018323349333639964179046087670924256844033023976357294465609837450896293470092363846597394119591147041820947728511577908597258937440448691028574113193082192256282521623141369722116564576291006772932683843223020535777443974782766685045588727737830062549515944486076320242513264645325050850314035151522103645363855180521430199812544536785080574799545414895316213153065707391507474649948494031013979774842329773328527619587273065023375841436788087361553872383524160912781058479973203647725738216832496930699453145954860671353600141323604350756466379670010161755529634798210656938394970456954147767894958883347543933508318081176447378021037038430137948930174739191815943316377457736015204434676547529016610820783455770257348481657283825396069451069788089106264394178683874382222775691961203063164077705582770820460075660712461568134253046293493355839884813875874365360136006362392826210010012899558680116246518407899801002969488044149110244972628209061248963893120367195235629751860866410741709407480985718287351558306349152284599607390566295904113504518699900753571671949913717879782134957489931053214662957559529015781388948439423308088586244536448614340485773410276639114149202697905398516429234210131052738474334737855097823779968757304304244220362723445581122327623605272661142224349931601167857126951880680263741187519638701863179829573543524703057358108643221224920065635288859939933713033060415960979338157107720469072980604510644806045341445027645345314190890888126597045288160250428514683552233600759289271101459214666203013436741790431180840659114316559267241245075997095302435263142400000%Z.
Lemma piu_zz_lcmseg_2048_2048 : Bid Z (piu_zz_zlcm_seg 2048 2048) piu_zz_lit_lcmseg_2048_2048.
Proof. apply Bid_intro. vm_compute. reflexivity. Qed.

Definition piu_zz_lit_lcm_4096 : Z := 30775068816701134298207426969956249464889492250759610008953942871958345023607415651718561640076862588289151161014914885838383595000589437531779091217718444413042260933800586775731372356680018323349333639964179046087670924256844033023976357294465609837450896293470092363846597394119591147041820947728511577908597258937440448691028574113193082192256282521623141369722116564576291006772932683843223020535777443974782766685045588727737830062549515944486076320242513264645325050850314035151522103645363855180521430199812544536785080574799545414895316213153065707391507474649948494031013979774842329773328527619587273065023375841436788087361553872383524160912781058479973203647725738216832496930699453145954860671353600141323604350756466379670010161755529634798210656938394970456954147767894958883347543933508318081176447378021037038430137948930174739191815943316377457736015204434676547529016610820783455770257348481657283825396069451069788089106264394178683874382222775691961203063164077705582770820460075660712461568134253046293493355839884813875874365360136006362392826210010012899558680116246518407899801002969488044149110244972628209061248963893120367195235629751860866410741709407480985718287351558306349152284599607390566295904113504518699900753571671949913717879782134957489931053214662957559529015781388948439423308088586244536448614340485773410276639114149202697905398516429234210131052738474334737855097823779968757304304244220362723445581122327623605272661142224349931601167857126951880680263741187519638701863179829573543524703057358108643221224920065635288859939933713033060415960979338157107720469072980604510644806045341445027645345314190890888126597045288160250428514683552233600759289271101459214666203013436741790431180840659114316559267241245075997095302435263142400000%Z.
Lemma piu_zz_lcmr_4096 : Bid Z (zz_lcm_range 4096) piu_zz_lit_lcm_4096.
Proof.
  apply Bid_intro.
  replace 4096%nat with (2048 + 2048)%nat by lia.
  pose proof (Bid_elim Z (zz_lcm_range (2048 + 2048)%nat)
                (Z.lcm (zz_lcm_range 2048) (piu_zz_zlcm_seg 2048 2048))
                (piu_zz_zlcm_range_seg 2048 2048)) as Hs.
  pose proof (Bid_elim Z (zz_lcm_range 2048) piu_zz_lit_lcm_2048 piu_zz_lcmr_2048) as H1.
  pose proof (Bid_elim Z (piu_zz_zlcm_seg 2048 2048) piu_zz_lit_lcmseg_2048_2048
                piu_zz_lcmseg_2048_2048) as H2.
  rewrite Hs, H1, H2.
  vm_compute. reflexivity.
Qed.

(* zz_in_Pn pointwise table: composites take the minimal prime factor    *)
(* witness, failing leaves take the cheap leaf computation, and          *)
(* in-window primes keep one full trial division.                        *)

End PiuzzTauEnclosure.

(* ================================================================== *)
(* Section W. Assumption audit: one Print Assumptions per named          *)
(* theorem/lemma; every entry must close under the global context.       *)
(* ================================================================== *)

Print Assumptions piu_zz_QleT_refl.
Print Assumptions piu_zz_QleT_trans.
Print Assumptions piu_zz_QleT_eq_l.
Print Assumptions piu_zz_QleT_eq_r.
Print Assumptions piu_zz_QeqT_sym.
Print Assumptions piu_zz_QeqT_trans.
Print Assumptions piu_zz_QeqT_mul_l.
Print Assumptions piu_zz_QeqT_mul_r.
Print Assumptions piu_zz_QeqT_of_eq.
Print Assumptions piu_zz_Qle_of_eq.
Print Assumptions piu_zz_qpow_Qeq.
Print Assumptions piu_zz_qpow_mul.
Print Assumptions piu_zz_qpow_pair.
Print Assumptions piu_zz_qpow_sq.
Print Assumptions piu_zz_qpow_powbase.
Print Assumptions piu_zz_qpow_one.
Print Assumptions piu_zz_qpow_nonneg.
Print Assumptions piu_zz_qpow_mono.
Print Assumptions piu_zz_qpow_anti_exp.
Print Assumptions piu_zz_mul3_mono.
Print Assumptions piu_zz_bernoulli_1526.
Print Assumptions piu_zz_qinv_anti.
Print Assumptions piu_zz_qdiv_anti.
Print Assumptions piu_zz_N3lo_sign.
Print Assumptions piu_zz_N3hi_sign.
Print Assumptions piu_zz_rho_u_win.
Print Assumptions piu_zz_rho_l_win.
Print Assumptions piu_zz_tau_margin.
Print Assumptions piu_zz_tau_step.
Print Assumptions piu_zz_tau_pref.
Print Assumptions piu_zz_tau_step_k.
Print Assumptions piu_zz_tau_even_guard.
Print Assumptions piu_zz_tau_odd_guard.
Print Assumptions piu_zz_low_margin.
Print Assumptions piu_zz_rho_l_above_cage.
Print Assumptions piu_zz_rho_u_sq.
Print Assumptions piu_zz_rho_l_sq.
Print Assumptions piu_zz_lamrho_u.
Print Assumptions piu_zz_absN1sq_lt_rho_u.
Print Assumptions piu_zz_rho_l_lt_absN1sq.
Print Assumptions piu_zz_fl_ge2.
Print Assumptions piu_zz_fl_even.
Print Assumptions piu_zz_c2fac_even_canon.
Print Assumptions piu_zz_c2fac_odd_canon.
Print Assumptions piu_zz_qpow_inv32.
Print Assumptions piu_zz_c2fac_even.
Print Assumptions piu_zz_c2fac_odd.
Print Assumptions piu_zz_base1526_prod.
Print Assumptions piu_zz_geo_1526.
Print Assumptions piu_zz_qpow_sq_Qeq.
Print Assumptions piu_zz_q36.
Print Assumptions piu_zz_q40.
Print Assumptions piu_zz_qpow_half2.
Print Assumptions piu_zz_qpow_half3.
Print Assumptions piu_zz_tau_pair_eq.
Print Assumptions piu_zz_tau_merge_eq.
Print Assumptions piu_zz_low_merge_eq.
Print Assumptions piu_zz_tau_even_core.
Print Assumptions piu_zz_tau_pair_eq_odd.
Print Assumptions piu_zz_tau_odd_core.
Print Assumptions piu_zz_low_pair_eq.
Print Assumptions piu_zz_c2fac_nonneg.
Print Assumptions piu_zz_zL_nonneg.
Print Assumptions piu_zz_chain_neg.
Print Assumptions piu_zz_low_even_core.
Print Assumptions piu_zz_low_odd_core.
Print Assumptions piu_zz_even_odd_sig.
Print Assumptions piu_zz_tau_face.
Print Assumptions piu_zz_low_face.
Print Assumptions piu_zz_wq_pos.
Print Assumptions piu_zz_zlcm_range_nonneg.
Print Assumptions piu_zz_zlcm_one_r.
Print Assumptions piu_zz_zlcm_range_seg.
Print Assumptions piu_zz_zprod_merge.
Print Assumptions piu_zz_zofnat_ltb2.
Print Assumptions piu_zz_nodiv_upto_hit.
Print Assumptions piu_zz_lcmr_512.
Print Assumptions piu_zz_lcmseg_512_512.
Print Assumptions piu_zz_lcmr_1024.
Print Assumptions piu_zz_lcmseg_1024_1024.
Print Assumptions piu_zz_lcmr_2048.
Print Assumptions piu_zz_lcmseg_2048_2048.
Print Assumptions piu_zz_lcmr_4096.
