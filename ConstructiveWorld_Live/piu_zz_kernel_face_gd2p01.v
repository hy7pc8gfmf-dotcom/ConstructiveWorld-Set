(* piu_zz_kernel_face_gd2p01.v -- kernel-face double exits on Set carriers. *)
(* Mission. Two exits of the integral-kernel face: (i) kernel positivity --   *)
(*   R_n(x) = 5 x^{2n} (x^4+6x^2+25)^{2n} / ((5+x)^{3n+1}(5-x)^{3n+1}) is     *)
(*   strictly positive on 0 < x < 5 (the discrete base of I_{A,B}(n) > 0);    *)
(*   (ii) a crude size guardrail |kernel_n(x)| <= 2^{37n} for |x| <= 1,       *)
(*   n >= 1; (iii) the pi-coefficient exit b_n = (-1)^n A_0/2: a nonzero      *)
(*   witness of A_0 transfers to a nonzero witness of b_n.                    *)
(* Dependencies. Stdlib QArith/ZArith/Qring/Lia/QArith.Qabs; landed modules   *)
(*   piu_zz_gauss_pair (qeqT) and piu_zz_kernel_sum (qleT, QltT, Qsq_nonneg,  *)
(*   Qmult_le_compat_l_spec, zz_sign, piu_zz_Aj).                             *)
(* References. Zeilberger-Zudilin 2020 v2 (arXiv:1912.06345), eq. (1)(2),     *)
(*   Lemma 6; carrier doctrine piu_zz_kernel_sum; landing shape               *)
(*   NsepBudgetVerify; samples A_1,0 = -2392 and b_1 = 1196.                  *)
(* Constructivity. Every statement face is Set-sorted: conclusions and all Q  *)
(*   premises ride the landed QltT/qleT/qeqT carriers; the lone nat premise   *)
(*   (0 < n) of the guardrail stays verbatim; the nonzero face uses the       *)
(*   qeqT-to-Empty_set function form, so no new Set carrier is cast and no    *)
(*   Prop component enters any carrier; the only Qlt-embedded Set wrapper in  *)
(*   play is the landed QltT of piu_zz_kernel_sum (single-constructor mirror  *)
(*   of the stdlib Qeq_bool/Qle_bool doctrine, declared here). Each Qed      *)
(*   closes a proof bridge whose body reasons in constructive Prop over the   *)
(*   carriers via single-constructor match elimination; the data face         *)
(*   (qpow, piu_zz_poly4, piu_zz_kernel, piu_zz_bcoef) stays transparent and  *)
(*   vm_compute is confined to concrete numeric pins and concrete-Z           *)
(*   discriminations. Zero axioms, zero assumptions, zero classical logic.    *)
(* Build. rocq c -native-compiler no -q -Q ConstructiveWorld_Live ""          *)
(*   piu_zz_kernel_face_gd2p01.v (driven by r237_compile.py).                 *)

From Stdlib Require Import QArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import Qring.
From Stdlib Require Import Lia.
From Stdlib Require Import QArith.Qabs.
Require Import piu_zz_gauss_pair.
Require Import piu_zz_kernel_sum.

(* ------------------------------------------------------------------ *)
(* nat-exponent Q power                                                *)
(* ------------------------------------------------------------------ *)

Fixpoint qpow (x : Q) (k : nat) : Q :=
  match k with
  | O => (1 # 1)%Q
  | S k' => x * qpow x k'
  end.

Lemma qpow_one : forall k : nat, qeqT (qpow (1 # 1)%Q k) (1 # 1)%Q.
Proof.
  induction k as [| k IH]; cbn [qpow].
  - apply qeqT_refl.
  - eapply qeqT_trans.
    + apply (qeqT_mul_l (qpow (1 # 1)%Q k) (1 # 1)%Q (1 # 1)%Q IH).
    + apply qeqT_intro. apply Qmult_1_l.
Qed.

Lemma qpow_nonneg : forall (k : nat) (a : Q),
  qleT (0 # 1)%Q a -> qleT (0 # 1)%Q (qpow a k).
Proof.
  induction k as [| k IH]; intros a Ha.
  - cbn [qpow]. apply qleT_intro. unfold Qle. cbn. lia.
  - cbn [qpow]. apply qleT_intro.
    pose proof (match Ha as H0 in qleT c d return (c <= d)%Q with
                | qleT_intro _ _ h => h end) as Ha'.
    pose proof (match (IH a Ha) as H0 in qleT c d return (c <= d)%Q with
                | qleT_intro _ _ h => h end) as HI.
    apply (Qle_trans (0 # 1) ((0 # 1)%Q * qpow a k) (a * qpow a k)).
    + rewrite Qmult_0_l. apply Qle_refl.
    + apply Qmult_le_compat_r; [ exact Ha' | exact HI ].
Qed.

Lemma qpow_pos : forall (k : nat) (x : Q),
  QltT (0 # 1)%Q x -> QltT (0 # 1)%Q (qpow x k).
Proof.
  induction k as [| k IH]; intros x Hx.
  - apply QltT_intro. unfold Qlt. cbn. lia.
  - apply QltT_intro. cbn [qpow]. apply Qmult_lt_0_compat.
    + pose proof (match Hx as H0 in QltT c d return (c < d)%Q with
                 | QltT_intro _ _ h => h end) as Hx'. exact Hx'.
    + exact (match IH x Hx as H0 in QltT c d return (c < d)%Q with
             | QltT_intro _ _ h => h end).
Qed.

Lemma qpow_le_mono : forall (k : nat) (a b : Q),
  qleT (0 # 1)%Q a -> qleT a b -> qleT (qpow a k) (qpow b k).
Proof.
  induction k as [| k IH]; intros a b Ha Hb.
  - cbn [qpow]. apply qleT_intro. apply Qle_refl.
  - cbn [qpow].
    pose proof (match Ha as H0 in qleT c d return (c <= d)%Q with
                | qleT_intro _ _ h => h end) as Ha'.
    pose proof (match Hb as H0 in qleT c d return (c <= d)%Q with
                | qleT_intro _ _ h => h end) as Hb'.
    pose proof (match (qpow_nonneg k a Ha) as H0 in qleT c d return (c <= d)%Q with
                | qleT_intro _ _ h => h end) as Hqa'.
    eapply qleT_trans.
    + apply (qleT_mul_le_compat_r a b (qpow a k) Hqa' Hb).
    + apply qleT_of_Qle.
      pose proof (match (Qmult_le_compat_l_spec (IH a b Ha Hb)
                  (qleT_of_Qle (Qle_trans (0 # 1) a b Ha' Hb'))) as H0 in qleT c d return (c <= d)%Q with
       | qleT_intro _ _ h => h end) as H.
      exact H.
Qed.

(* ------------------------------------------------------------------ *)
(* Q order and absolute-value micro-bridges                            *)
(* ------------------------------------------------------------------ *)

Lemma qplus_inv_r : forall q : Q, qeqT (q + (- q)) (0 # 1)%Q.
Proof.
  intros q. destruct q as [qn qd]. apply qeqT_intro.
  unfold Qeq. cbn [Qplus Qopp Qnum Qden Pos.mul]. lia.
Qed.

Lemma qplus_pos_pos : forall a b : Q,
  QltT (0 # 1)%Q a -> QltT (0 # 1)%Q b -> QltT (0 # 1)%Q (a + b).
Proof.
  intros a b Ha Hb. apply QltT_intro.
  pose proof (match Ha as H0 in QltT c d return (c < d)%Q with
              | QltT_intro _ _ h => h end) as Ha'.
  pose proof (match Hb as H0 in QltT c d return (c < d)%Q with
              | QltT_intro _ _ h => h end) as Hb'.
  assert (H00 : ((0 # 1)%Q == (0 # 1)%Q + (0 # 1)%Q)%Q) by reflexivity.
  rewrite H00. apply (Qplus_lt_compat (0 # 1) a (0 # 1) b); assumption.
Qed.

Lemma qplus_pos_le : forall a b : Q,
  qleT (0 # 1)%Q a -> QltT (0 # 1)%Q b -> QltT (0 # 1)%Q (a + b).
Proof.
  intros a b Ha Hb. apply QltT_intro. rewrite (Qplus_comm a b).
  pose proof (match Ha as H0 in qleT c d return (c <= d)%Q with
              | qleT_intro _ _ h => h end) as Ha'.
  pose proof (match Hb as H0 in QltT c d return (c < d)%Q with
              | QltT_intro _ _ h => h end) as Hb'.
  assert (H00 : ((0 # 1)%Q == (0 # 1)%Q + (0 # 1)%Q)%Q) by reflexivity.
  rewrite H00. apply (Qplus_lt_le_compat (0 # 1) b (0 # 1) a); assumption.
Qed.

Lemma qsub_pos : forall a b : Q, QltT b a -> QltT (0 # 1)%Q (a - b).
Proof.
  intros a b H. apply QltT_intro.
  pose proof (match H as H0 in QltT c d return (c < d)%Q with
              | QltT_intro _ _ h => h end) as H'.
  pose proof (match (qplus_inv_r b) as H0 in qeqT u v return (u == v)%Q with
              | qeqT_intro _ _ h => h end) as Hinv.
  rewrite <- Hinv.
  apply (Qplus_lt_le_compat b a (- b) (- b)).
  - exact H'.
  - apply Qle_refl.
Qed.

Lemma qeq_le_l : forall a b : Q, qeqT a b -> qleT a b.
Proof.
  intros a b H. apply qleT_intro.
  pose proof (match H as H0 in qeqT u v return (u == v)%Q with
              | qeqT_intro _ _ h => h end) as H'.
  unfold Qle. rewrite H'. apply Z.le_refl.
Qed.

Lemma qinv_pos : forall b : Q, QltT (0 # 1)%Q b -> QltT (0 # 1)%Q (/ b).
Proof.
  intros b Hb. apply QltT_intro.
  pose proof (match Hb as H0 in QltT c d return (c < d)%Q with
              | QltT_intro _ _ h => h end) as Hb'.
  destruct b as [bn bd].
  unfold Qlt in Hb'. cbn [Qnum Qden] in Hb'.
  unfold Qlt. destruct bn as [| p | p]; cbn [Qinv Qnum Qden]; lia.
Qed.

Lemma qinv_le_one : forall v : Q, qleT (1 # 1)%Q v -> qleT (Qabs (/ v)) (1 # 1)%Q.
Proof.
  intros v Hv. apply qleT_intro.
  pose proof (match Hv as H0 in qleT c d return (c <= d)%Q with
              | qleT_intro _ _ h => h end) as Hv'.
  destruct v as [vn vd].
  unfold Qle in Hv'. cbn [Qnum Qden] in Hv'.
  unfold Qabs, Qle.
  destruct vn as [| p | p]; cbn [Qinv Qnum Qden Z.abs]; lia.
Qed.

Lemma qabs_mult : forall a b : Q, qeqT (Qabs (a * b)) (Qabs a * Qabs b).
Proof.
  intros a b. destruct a as [an ad]. destruct b as [bn bd].
  apply qeqT_intro.
  unfold Qabs, Qeq. cbn [Qmult Qnum Qden].
  rewrite Z.abs_mul. reflexivity.
Qed.

Lemma qabs_le_bounds : forall x : Q,
  qleT (Qabs x) (1 # 1)%Q -> qleT ((-1 # 1)%Q) x * qleT x (1 # 1)%Q.
Proof.
  intros x H.
  pose proof (match H as H0 in qleT c d return (c <= d)%Q with
              | qleT_intro _ _ h => h end) as H'.
  split.
  - apply qleT_intro.
    destruct (Qlt_le_dec 0 x) as [Hlt | Hle].
    + rewrite (Qabs_pos x (Qlt_le_weak 0 x Hlt)) in H'.
      apply (Qle_trans (-1 # 1) (0 # 1)).
      * unfold Qle. cbn. lia.
      * apply (Qlt_le_weak 0 x). exact Hlt.
    + rewrite (Qabs_neg x Hle) in H'.
      pose proof (Qopp_le_compat (- x) (1 # 1) H') as H1.
      assert (H2 : ((- (1 # 1)) == (-1 # 1))%Q) by reflexivity.
      rewrite H2 in H1.
      assert (H3 : (- (- x) == x)%Q) by ring.
      rewrite H3 in H1.
      exact H1.
  - apply qleT_intro.
    destruct (Qlt_le_dec 0 x) as [Hlt | Hle].
    + rewrite (Qabs_pos x (Qlt_le_weak 0 x Hlt)) in H'. exact H'.
    + apply (Qle_trans x (0 # 1)).
      * exact Hle.
      * unfold Qle. cbn. lia.
Qed.

Lemma qfive_add_ge : forall x : Q,
  qleT ((-1 # 1)%Q) x -> qleT (4 # 1)%Q ((5 # 1)%Q + x).
Proof.
  intros x H. apply qleT_intro.
  pose proof (match H as H0 in qleT c d return (c <= d)%Q with
              | qleT_intro _ _ h => h end) as H'.
  destruct x as [xn xd].
  unfold Qle in H'. cbn [Qnum Qden] in H'.
  unfold Qle. cbn [Qplus Qnum Qden]. lia.
Qed.

Lemma qfive_sub_ge : forall x : Q,
  qleT x (1 # 1)%Q -> qleT (4 # 1)%Q ((5 # 1)%Q - x).
Proof.
  intros x H. apply qleT_intro.
  pose proof (match H as H0 in qleT c d return (c <= d)%Q with
              | qleT_intro _ _ h => h end) as H'.
  destruct x as [xn xd].
  unfold Qle in H'. cbn [Qnum Qden] in H'.
  unfold Qle. cbn [Qminus Qplus Qopp Qnum Qden]. lia.
Qed.

Lemma qabs_div_pos : forall a d : Q,
  qleT (0 # 1)%Q a -> qleT (1 # 1)%Q d -> qleT (Qabs (Qdiv a d)) a.
Proof.
  intros a d Ha Hd. apply qleT_intro.
  pose proof (match Ha as H0 in qleT c d0 return (c <= d0)%Q with
              | qleT_intro _ _ h => h end) as Ha'.
  pose proof (match Hd as H0 in qleT c d0 return (c <= d0)%Q with
              | qleT_intro _ _ h => h end) as Hd'.
  assert (Heq : (Qabs (Qdiv a d) == Qabs a * Qabs (/ d))%Q).
  { pose proof (match (qabs_mult a (/ d)) as H0 in qeqT u v return (u == v)%Q with
                | qeqT_intro _ _ h => h end) as Hm.
    exact Hm. }
  assert (Hinvp : (0 < / d)%Q).
  { assert (Hd1 : ((0 # 1)%Q < (1 # 1)%Q)%Q) by (unfold Qlt; cbn; lia).
    pose proof (match (qinv_pos d (QltT_intro (0 # 1)%Q d
                            (Qlt_le_trans (0 # 1) (1 # 1) d Hd1 Hd')))
                as H0 in QltT c d0 return (c < d0)%Q with
                | QltT_intro _ _ h => h end) as H.
    exact H. }
  assert (Hinv1 : (/ d <= (1 # 1)%Q)%Q).
  { pose proof (match (qinv_le_one d (qleT_of_Qle Hd')) as H0 in qleT c d0 return (c <= d0)%Q with
                | qleT_intro _ _ h => h end) as Hq.
    rewrite (Qabs_pos (/ d) (Qlt_le_weak (0 # 1)%Q (/ d) Hinvp)) in Hq.
    exact Hq. }
  rewrite Heq.
  rewrite (Qabs_pos a Ha').
  rewrite (Qabs_pos (/ d) (Qlt_le_weak (0 # 1)%Q (/ d) Hinvp)).
  eapply Qle_trans.
  - pose proof (match (Qmult_le_compat_l_spec (qleT_of_Qle Hinv1) (qleT_of_Qle Ha')) as H0 in qleT c d0 return (c <= d0)%Q with
       | qleT_intro _ _ h => h end) as H. exact H.
  - rewrite Qmult_1_r. apply Qle_refl.
Qed.

Lemma qpow_qmake_nat : forall p k : nat,
  qeqT (qpow ((Z.of_nat p # 1)%Q) k) ((Z.of_nat (p ^ k)) # 1)%Q.
Proof.
  intros p k. induction k as [| k IH].
  - cbn [qpow Qmult]. rewrite Nat.pow_0_r. apply qeqT_refl.
  - cbn [qpow]. rewrite Nat.pow_succ_r'. rewrite Nat2Z.inj_mul.
    eapply qeqT_trans.
    + apply (qeqT_mul_l (qpow ((Z.of_nat p # 1)%Q) k) ((Z.of_nat (p ^ k)) # 1)%Q
                        ((Z.of_nat p # 1)%Q) IH).
    + cbn [Qmult Pos.mul]. apply qeqT_refl.
Qed.

(* ------------------------------------------------------------------ *)
(* Definition face: the integrand kernel and the pi coefficient        *)
(* ------------------------------------------------------------------ *)

Definition piu_zz_poly4 (x : Q) : Q :=
  (((x * x) * (x * x)) + ((6 # 1)%Q * (x * x)) + (25 # 1)%Q)%Q.

Definition piu_zz_kernel (n : nat) (x : Q) : Q :=
  Qdiv
    ((5 # 1)%Q * (qpow (x * x) (2 * n) * qpow (piu_zz_poly4 x) (2 * n))%Q)
    (qpow ((5 # 1)%Q + x) (3 * n + 1) * qpow ((5 # 1)%Q - x) (3 * n + 1))%Q.

Definition piu_zz_bcoef (n : nat) : Q :=
  (zz_sign n * (piu_zz_Aj n 0 * (1 # 2)%Q))%Q.

(* ------------------------------------------------------------------ *)
(* Exit one (kernel positivity): the integrand is strictly positive    *)
(* ------------------------------------------------------------------ *)

Theorem piu_zz_kernel_pos : forall (n : nat) (x : Q),
  QltT (0 # 1)%Q x -> QltT x (5 # 1)%Q ->
  QltT (0 # 1)%Q (piu_zz_kernel n x).
Proof.
  intros n x Hx Hx5.
  pose proof (match Hx as H0 in QltT c d return (c < d)%Q with
              | QltT_intro _ _ h => h end) as Hx'.
  pose proof (match Hx5 as H0 in QltT c d return (c < d)%Q with
              | QltT_intro _ _ h => h end) as Hx5'.
  assert (Hxx : ((0 # 1)%Q < (x * x))%Q) by (apply Qmult_lt_0_compat; assumption).
  assert (H6 : ((0 # 1)%Q <= (6 # 1)%Q * (x * x))%Q).
  { eapply Qle_trans;
      [ | apply (Qmult_le_compat_r (0 # 1) (6 # 1) (x * x));
          [ unfold Qle; cbn; lia | pose proof (match (Qsq_nonneg x) as H0 in qleT c d return (c <= d)%Q with
       | qleT_intro _ _ h => h end) as H; exact H ] ].
    rewrite Qmult_0_l. apply Qle_refl. }
  assert (Hsum0 : ((0 # 1)%Q <= ((x * x) * (x * x) + (6 # 1)%Q * (x * x)))%Q).
  { assert (H00 : ((0 # 1)%Q == (0 # 1)%Q + (0 # 1)%Q)%Q) by reflexivity.
    rewrite H00. apply Qplus_le_compat.
    + pose proof (match (Qsq_nonneg (x * x)) as H0 in qleT c d return (c <= d)%Q with
       | qleT_intro _ _ h => h end) as H. exact H.
    + exact H6. }
  assert (Hp4 : ((0 # 1)%Q < piu_zz_poly4 x)%Q).
  { assert (Hlt4 : QltT (0 # 1)%Q
                (((x * x) * (x * x) + (6 # 1)%Q * (x * x)) + (25 # 1)%Q)%Q).
    { unfold piu_zz_poly4.
      apply (qplus_pos_le ((x * x) * (x * x) + (6 # 1)%Q * (x * x))%Q (25 # 1)%Q).
      - apply qleT_of_Qle. exact Hsum0.
      - apply QltT_intro. unfold Qlt. cbn. lia. }
    unfold piu_zz_poly4.
    exact (match Hlt4 as H0 in QltT c d return (c < d)%Q with
           | QltT_intro _ _ h => h end). }
  assert (Hq1 : ((0 # 1)%Q < qpow (x * x) (2 * n))%Q).
  { pose proof (match (qpow_pos (2 * n) (x * x) (QltT_intro (0 # 1)%Q (x * x)%Q Hxx))
                as H0 in QltT c d return (c < d)%Q with
                | QltT_intro _ _ h => h end) as H.
    exact H. }
  assert (Hq2 : ((0 # 1)%Q < qpow (piu_zz_poly4 x) (2 * n))%Q).
  { pose proof (match (qpow_pos (2 * n) (piu_zz_poly4 x)
                            (QltT_intro (0 # 1)%Q (piu_zz_poly4 x)%Q Hp4))
                as H0 in QltT c d return (c < d)%Q with
                | QltT_intro _ _ h => h end) as H.
    exact H. }
  assert (Hdx : ((0 # 1)%Q < ((5 # 1)%Q + x))%Q).
  { assert (H05 : ((0 # 1)%Q < (5 # 1)%Q)%Q) by (unfold Qlt; cbn; lia).
    pose proof (match (qplus_pos_pos (5 # 1)%Q x
                            (QltT_intro (0 # 1)%Q (5 # 1)%Q H05) Hx)
                as H0 in QltT c d return (c < d)%Q with
                | QltT_intro _ _ h => h end) as H.
    exact H. }
  assert (Hdxp : ((0 # 1)%Q < ((5 # 1)%Q - x))%Q).
  { pose proof (match (qsub_pos (5 # 1)%Q x Hx5) as H0 in QltT c d return (c < d)%Q with
                | QltT_intro _ _ h => h end) as H.
    exact H. }
  assert (HD : ((0 # 1)%Q <
                (qpow ((5 # 1)%Q + x) (3 * n + 1) * qpow ((5 # 1)%Q - x) (3 * n + 1)))%Q).
  { apply Qmult_lt_0_compat.
    - exact (match (qpow_pos (3 * n + 1) ((5 # 1)%Q + x)
                            (QltT_intro (0 # 1)%Q ((5 # 1)%Q + x)%Q Hdx))
             as H0 in QltT c d return (c < d)%Q with
             | QltT_intro _ _ h => h end).
    - exact (match (qpow_pos (3 * n + 1) ((5 # 1)%Q - x)
                            (QltT_intro (0 # 1)%Q ((5 # 1)%Q - x)%Q Hdxp))
             as H0 in QltT c d return (c < d)%Q with
             | QltT_intro _ _ h => h end). }
  apply QltT_intro. unfold piu_zz_kernel. cbn [Qdiv].
  apply Qmult_lt_0_compat.
  - apply Qmult_lt_0_compat.
    + unfold Qlt. cbn. lia.
    + apply Qmult_lt_0_compat; [ exact Hq1 | exact Hq2 ].
  - exact (match (qinv_pos ((qpow ((5 # 1)%Q + x) (3 * n + 1)
                            * qpow ((5 # 1)%Q - x) (3 * n + 1))%Q)
                    (QltT_intro (0 # 1)%Q
                       ((qpow ((5 # 1)%Q + x) (3 * n + 1)
                       * qpow ((5 # 1)%Q - x) (3 * n + 1))%Q) HD))
           as H0 in QltT c d return (c < d)%Q with
           | QltT_intro _ _ h => h end).
Qed.

(* ------------------------------------------------------------------ *)
(* Exit two (crude size guardrail): |kernel_n(x)| <= 2^{37n}           *)
(* ------------------------------------------------------------------ *)

Theorem piu_zz_kernel_size : forall (n : nat) (x : Q),
  qleT (Qabs x) (1 # 1)%Q -> (0 < n)%nat ->
  qleT (Qabs (piu_zz_kernel n x)) ((Z.of_nat (2 ^ (37 * n)) # 1)%Q).
Proof.
  intros n x Habs Hn.
  pose proof (match Habs as H0 in qleT c d return (c <= d)%Q with
              | qleT_intro _ _ h => h end) as Habs'.
  destruct (qabs_le_bounds x Habs) as [Hm1 H1].
  pose proof (match Hm1 as H0 in qleT c d return (c <= d)%Q with
              | qleT_intro _ _ h => h end) as Hm1'.
  pose proof (match H1 as H0 in qleT c d return (c <= d)%Q with
              | qleT_intro _ _ h => h end) as H1p.
  assert (H01 : ((0 # 1)%Q <= (1 # 1)%Q)%Q) by (unfold Qle; cbn; lia).
  assert (H04 : ((0 # 1)%Q <= (4 # 1)%Q)%Q) by (unfold Qle; cbn; lia).
  assert (H14 : ((1 # 1)%Q <= (4 # 1)%Q)%Q) by (unfold Qle; cbn; lia).
  pose proof (match (qfive_add_ge x Hm1) as H0 in qleT c d return (c <= d)%Q with
              | qleT_intro _ _ h => h end) as Hbx1.
  pose proof (match (qfive_sub_ge x H1) as H0 in qleT c d return (c <= d)%Q with
              | qleT_intro _ _ h => h end) as Hbx2.
  assert (Hstep4 : (qpow (1 # 1)%Q (3 * n + 1) <= qpow (4 # 1)%Q (3 * n + 1))%Q).
  { pose proof (match (qpow_le_mono (3 * n + 1) (1 # 1) (4 # 1)
                             (qleT_of_Qle H01) (qleT_of_Qle H14))
                as H0 in qleT c d return (c <= d)%Q with
                | qleT_intro _ _ h => h end) as H.
    exact H. }
  assert (HA1 : ((1 # 1)%Q <= qpow ((5 # 1)%Q + x) (3 * n + 1))%Q).
  { pose proof (match (qpow_le_mono (3 * n + 1) (4 # 1) ((5 # 1)%Q + x)
                             (qleT_of_Qle H04) (qleT_of_Qle Hbx1))
                as H0 in qleT c d return (c <= d)%Q with
                | qleT_intro _ _ h => h end) as HA1'.
    pose proof (match (qpow_one (3 * n + 1)) as H0 in qeqT u v return (u == v)%Q with
                | qeqT_intro _ _ h => h end) as Hq1.
    rewrite <- Hq1.
    eapply Qle_trans; [ exact Hstep4 | exact HA1' ]. }
  assert (HA2 : ((1 # 1)%Q <= qpow ((5 # 1)%Q - x) (3 * n + 1))%Q).
  { pose proof (match (qpow_le_mono (3 * n + 1) (4 # 1) ((5 # 1)%Q - x)
                             (qleT_of_Qle H04) (qleT_of_Qle Hbx2))
                as H0 in qleT c d return (c <= d)%Q with
                | qleT_intro _ _ h => h end) as HA2'.
    pose proof (match (qpow_one (3 * n + 1)) as H0 in qeqT u v return (u == v)%Q with
                | qeqT_intro _ _ h => h end) as Hq1.
    rewrite <- Hq1.
    eapply Qle_trans; [ exact Hstep4 | exact HA2' ]. }
  assert (HD1 : ((1 # 1)%Q <=
                (qpow ((5 # 1)%Q + x) (3 * n + 1) * qpow ((5 # 1)%Q - x) (3 * n + 1)))%Q).
  { assert (Hunit : (((1 # 1)%Q * (1 # 1)%Q) == (1 # 1)%Q)%Q) by reflexivity.
    rewrite <- Hunit.
    eapply Qle_trans.
    - apply (Qmult_le_compat_r (1 # 1) (qpow ((5 # 1)%Q + x) (3 * n + 1)) (1 # 1)).
      + exact HA1.
      + unfold Qle. cbn. lia.
    - assert (Hdxq0 : ((0 # 1)%Q <= qpow ((5 # 1)%Q + x) (3 * n + 1))%Q).
      { assert (Hdxqp : QltT (0 # 1)%Q (qpow ((5 # 1)%Q + x) (3 * n + 1))).
        { apply (qpow_pos (3 * n + 1)).
          apply QltT_intro.
          apply (Qlt_le_trans (0 # 1) (4 # 1)); [ unfold Qlt; cbn; lia | exact Hbx1 ]. }
        apply (Qlt_le_weak (0 # 1)%Q (qpow ((5 # 1)%Q + x) (3 * n + 1))).
        exact (match Hdxqp as H0 in QltT c d return (c < d)%Q with
               | QltT_intro _ _ h => h end). }
      pose proof (match (Qmult_le_compat_l_spec (qleT_of_Qle HA2) (qleT_of_Qle Hdxq0)) as H0 in qleT c d return (c <= d)%Q with
       | qleT_intro _ _ h => h end) as H. exact H. }
  assert (Hxx1 : ((x * x) <= (1 # 1)%Q)%Q).
  { destruct (Qlt_le_dec 0 x) as [Hlt | Hle].
    - rewrite (Qabs_pos x (Qlt_le_weak 0 x Hlt)) in Habs'.
      assert (Hs1 : ((x * x) <= ((1 # 1)%Q * x))%Q)
        by (apply (Qmult_le_compat_r x (1 # 1));
            [ exact Habs' | apply (Qlt_le_weak 0); exact Hlt ]).
      assert (Hs2 : (((1 # 1)%Q * x) <= ((1 # 1)%Q * (1 # 1)%Q))%Q).
      { pose proof (match (Qmult_le_compat_l_spec (qleT_of_Qle Habs') (qleT_of_Qle H01)) as H0 in qleT c d return (c <= d)%Q with
       | qleT_intro _ _ h => h end) as H. exact H. }
      assert (He11 : (((1 # 1)%Q * (1 # 1)%Q) == (1 # 1)%Q)%Q) by reflexivity.
      eapply Qle_trans; [ exact Hs1 | ].
      eapply Qle_trans; [ exact Hs2 | ].
      rewrite He11. apply Qle_refl.
    - rewrite (Qabs_neg x Hle) in Habs'.
      assert (Hneg : ((x * x) == ((- x) * (- x)))%Q) by ring.
      rewrite Hneg.
      assert (Hnx : ((0 # 1)%Q <= (- x))%Q).
      { pose proof (Qopp_le_compat x (0 # 1) Hle) as H1'.
        assert (H2' : ((- (0 # 1)) == (0 # 1))%Q) by reflexivity.
        rewrite H2' in H1'. exact H1'. }
      assert (Hs1 : (((- x) * (- x)) <= ((1 # 1)%Q * (- x)))%Q)
        by (apply (Qmult_le_compat_r (- x) (1 # 1)); [ exact Habs' | exact Hnx ]).
      assert (Hs2 : (((1 # 1)%Q * (- x)) <= ((1 # 1)%Q * (1 # 1)%Q))%Q).
      { pose proof (match (Qmult_le_compat_l_spec (qleT_of_Qle Habs') (qleT_of_Qle H01)) as H0 in qleT c d return (c <= d)%Q with
       | qleT_intro _ _ h => h end) as H. exact H. }
      assert (He11 : (((1 # 1)%Q * (1 # 1)%Q) == (1 # 1)%Q)%Q) by reflexivity.
      eapply Qle_trans; [ exact Hs1 | ].
      eapply Qle_trans; [ exact Hs2 | ].
      rewrite He11. apply Qle_refl. }
  assert (Hx4 : (((x * x) * (x * x)) <= ((1 # 1)%Q * (1 # 1)%Q))%Q).
  { eapply Qle_trans.
    - apply (Qmult_le_compat_r (x * x) (1 # 1) (x * x));
        [ exact Hxx1 | pose proof (match (Qsq_nonneg x) as H0 in qleT c d return (c <= d)%Q with
       | qleT_intro _ _ h => h end) as H; exact H ].
    - pose proof (match (Qmult_le_compat_l_spec (qleT_of_Qle Hxx1) (qleT_of_Qle H01)) as H0 in qleT c d return (c <= d)%Q with
       | qleT_intro _ _ h => h end) as H. exact H. }
  assert (H06 : ((0 # 1)%Q <= (6 # 1)%Q)%Q) by (unfold Qle; cbn; lia).
  assert (Hx6 : (((6 # 1)%Q * (x * x)) <= ((6 # 1)%Q * (1 # 1)%Q))%Q).
  { pose proof (match (Qmult_le_compat_l_spec (qleT_of_Qle Hxx1) (qleT_of_Qle H06)) as H0 in qleT c d return (c <= d)%Q with
       | qleT_intro _ _ h => h end) as H. exact H. }
  assert (Hp4b : (piu_zz_poly4 x <=
                (((1 # 1)%Q * (1 # 1)%Q) + ((6 # 1)%Q * (1 # 1)%Q)) + (25 # 1)%Q)%Q).
  { unfold piu_zz_poly4. apply Qplus_le_compat.
    - apply Qplus_le_compat; [ exact Hx4 | exact Hx6 ].
    - apply Qle_refl. }
  assert (H4b : ((0 # 1)%Q <= piu_zz_poly4 x)%Q).
  { assert (Hp4pos : ((0 # 1)%Q < piu_zz_poly4 x)%Q).
    { assert (Hsum0 : ((0 # 1)%Q <= ((x * x) * (x * x) + (6 # 1)%Q * (x * x)))%Q).
      { assert (H00 : ((0 # 1)%Q == (0 # 1)%Q + (0 # 1)%Q)%Q) by reflexivity.
        rewrite H00. apply Qplus_le_compat.
        + pose proof (match (Qsq_nonneg (x * x)) as H0 in qleT c d return (c <= d)%Q with
       | qleT_intro _ _ h => h end) as H. exact H.
        + eapply Qle_trans;
            [ | apply (Qmult_le_compat_r (0 # 1) (6 # 1) (x * x));
                [ unfold Qle; cbn; lia | pose proof (match (Qsq_nonneg x) as H0 in qleT c d return (c <= d)%Q with
       | qleT_intro _ _ h => h end) as H; exact H ] ].
          rewrite Qmult_0_l. apply Qle_refl. }
      assert (Hlt4 : QltT (0 # 1)%Q
                  (((x * x) * (x * x) + (6 # 1)%Q * (x * x)) + (25 # 1)%Q)%Q).
      { unfold piu_zz_poly4.
        apply (qplus_pos_le ((x * x) * (x * x) + (6 # 1)%Q * (x * x))%Q (25 # 1)%Q).
        - apply qleT_of_Qle. exact Hsum0.
        - apply QltT_intro. unfold Qlt. cbn. lia. }
      unfold piu_zz_poly4.
      exact (match Hlt4 as H0 in QltT c d return (c < d)%Q with
             | QltT_intro _ _ h => h end). }
    apply (Qlt_le_weak (0 # 1)%Q (piu_zz_poly4 x)). exact Hp4pos. }
  assert (H32q : ((((1 # 1)%Q * (1 # 1)%Q) + ((6 # 1)%Q * (1 # 1)%Q)) + (25 # 1)%Q)
                == ((Z.of_nat 32) # 1)%Q) by reflexivity.
  assert (Hq32 : (qpow (piu_zz_poly4 x) (2 * n) <= ((Z.of_nat (2 ^ (10 * n))) # 1)%Q)%Q).
  { assert (Hconv : (qpow (((Z.of_nat 32) # 1)%Q) (2 * n)
                   == ((Z.of_nat (32 ^ (2 * n))) # 1)%Q)).
    { pose proof (match (qpow_qmake_nat 32 (2 * n)) as H0 in qeqT u v return (u == v)%Q with
                  | qeqT_intro _ _ h => h end) as H.
      exact H. }
    assert (Hpow : ((32 ^ (2 * n)) = (2 ^ (10 * n)))%nat).
    { replace 32%nat with (2 ^ 5)%nat by reflexivity.
      rewrite <- Nat.pow_mul_r.
      replace (5 * (2 * n))%nat with (10 * n)%nat by lia.
      reflexivity. }
    assert (Hp432 : (piu_zz_poly4 x <= ((Z.of_nat 32) # 1)%Q)%Q).
    { rewrite <- H32q. exact Hp4b. }
    pose proof (match (qpow_le_mono (2 * n) (piu_zz_poly4 x) ((Z.of_nat 32) # 1)
                             (qleT_of_Qle H4b) (qleT_of_Qle Hp432))
                as H0 in qleT c d return (c <= d)%Q with
                | qleT_intro _ _ h => h end) as Hmono.
    eapply Qle_trans; [ exact Hmono | ].
    rewrite Hconv. rewrite Hpow. apply Qle_refl. }
  pose proof (match (Qsq_nonneg x) as H0 in qleT c d return (c <= d)%Q with
              | qleT_intro _ _ h => h end) as Hxx0p.
  assert (Hqxx : (qpow (x * x) (2 * n) <= (1 # 1)%Q)%Q).
  { pose proof (match (qpow_le_mono (2 * n) (x * x) (1 # 1)
                             (qleT_of_Qle Hxx0p) (qleT_of_Qle Hxx1))
                as H0 in qleT c d return (c <= d)%Q with
                | qleT_intro _ _ h => h end) as Hmono.
    pose proof (match (qpow_one (2 * n)) as H0 in qeqT u v return (u == v)%Q with
                | qeqT_intro _ _ h => h end) as Hq1.
    rewrite Hq1 in Hmono. exact Hmono. }
  assert (Hqxx0 : ((0 # 1)%Q <= qpow (x * x) (2 * n))%Q).
  { pose proof (match (qpow_nonneg (2 * n) (x * x) (qleT_of_Qle Hxx0p))
                as H0 in qleT c d return (c <= d)%Q with
                | qleT_intro _ _ h => h end) as H.
    exact H. }
  assert (Hp40 : ((0 # 1)%Q <= qpow (piu_zz_poly4 x) (2 * n))%Q).
  { pose proof (match (qpow_nonneg (2 * n) (piu_zz_poly4 x) (qleT_of_Qle H4b))
                as H0 in qleT c d return (c <= d)%Q with
                | qleT_intro _ _ h => h end) as H.
    exact H. }
  assert (Hprod0 : ((0 # 1)%Q <=
                  (qpow (x * x) (2 * n) * qpow (piu_zz_poly4 x) (2 * n)))%Q).
  { eapply Qle_trans;
      [ | apply (Qmult_le_compat_r (0 # 1) (qpow (x * x) (2 * n))
                   (qpow (piu_zz_poly4 x) (2 * n)));
          [ exact Hqxx0 | exact Hp40 ] ].
    rewrite Qmult_0_l. apply Qle_refl. }
  assert (Hprod1 : ((qpow (x * x) (2 * n) * qpow (piu_zz_poly4 x) (2 * n)) <=
                  ((1 # 1)%Q * ((Z.of_nat (2 ^ (10 * n))) # 1)))%Q).
  { eapply Qle_trans.
    - apply (Qmult_le_compat_r (qpow (x * x) (2 * n)) (1 # 1));
        [ exact Hqxx | exact Hp40 ].
    - pose proof (match (Qmult_le_compat_l_spec (qleT_of_Qle Hq32) (qleT_of_Qle H01)) as H0 in qleT c d return (c <= d)%Q with
       | qleT_intro _ _ h => h end) as H. exact H. }
  assert (H58 : (((5 # 1)%Q * ((Z.of_nat (2 ^ (10 * n))) # 1))%Q <=
               (((1 # 1)%Q * ((Z.of_nat (2 ^ (10 * n + 3))) # 1))%Q))%Q).
  { assert (HLle : (((5 # 1)%Q * ((Z.of_nat (2 ^ (10 * n))) # 1))%Q <=
                  (((Z.of_nat (5 * 2 ^ (10 * n))) # 1)%Q))%Q).
    { unfold Qle. cbn [Qmult Qnum Qden Pos.mul]. rewrite !Z.mul_1_r.
      replace 5%Z with (Z.of_nat 5)%Z by reflexivity.
      rewrite <- Nat2Z.inj_mul.
      apply (proj1 (Nat2Z.inj_le (5 * 2 ^ (10 * n)) (5 * 2 ^ (10 * n)))).
      apply Nat.le_refl. }
    assert (HRle2 : (((Z.of_nat (1 * 2 ^ (10 * n + 3))) # 1)%Q <=
                   (((1 # 1)%Q * ((Z.of_nat (2 ^ (10 * n + 3))) # 1))%Q))%Q).
    { unfold Qle. cbn [Qmult Qnum Qden Pos.mul]. rewrite !Z.mul_1_r.
      replace (1 * Z.of_nat (2 ^ (10 * n + 3)))%Z
        with (Z.of_nat (2 ^ (10 * n + 3)))%Z by lia.
      apply (proj1 (Nat2Z.inj_le (1 * 2 ^ (10 * n + 3)) (2 ^ (10 * n + 3)))).
      lia. }
    eapply Qle_trans; [ exact HLle | ].
    eapply Qle_trans; [ | exact HRle2 ].
    unfold Qle. cbn [Qnum Qden]. repeat rewrite Z.mul_1_r.
    apply (proj1 (Nat2Z.inj_le (5 * 2 ^ (10 * n)) (1 * 2 ^ (10 * n + 3)))).
    assert (Hpow : (1 * 2 ^ (10 * n + 3) = 8 * 2 ^ (10 * n))%nat).
    { replace (10 * n + 3)%nat with (3 + 10 * n)%nat by lia.
      rewrite Nat.pow_add_r.
      replace (2 ^ 3)%nat with 8%nat by reflexivity.
      lia. }
    rewrite Hpow.
    apply (Nat.mul_le_mono_r 5 8 (2 ^ (10 * n))).
    lia. }
  assert (H05 : ((0 # 1)%Q <= (5 # 1)%Q)%Q) by (unfold Qle; cbn; lia).
  assert (HNB : (((5 # 1)%Q * (qpow (x * x) (2 * n) * qpow (piu_zz_poly4 x) (2 * n))) <=
               (((1 # 1)%Q * ((Z.of_nat (2 ^ (10 * n + 3))) # 1))%Q))%Q).
  { eapply Qle_trans.
    - pose proof (match (Qmult_le_compat_l_spec (qleT_of_Qle Hprod1) (qleT_of_Qle H05)) as H0 in qleT c d return (c <= d)%Q with
       | qleT_intro _ _ h => h end) as H. exact H.
    - rewrite Qmult_1_l. exact H58. }
  assert (H37 : (((Z.of_nat (2 ^ (10 * n + 3))) # 1)%Q
               <= ((Z.of_nat (2 ^ (37 * n))) # 1)%Q)%Q).
  { unfold Qle. cbn [Qnum Qden Qmult].
    repeat rewrite Z.mul_1_r.
    apply (proj1 (Nat2Z.inj_le (2 ^ (10 * n + 3)) (2 ^ (37 * n)))).
    apply Nat.pow_le_mono_r; lia. }
  assert (HkN : qleT (Qabs (piu_zz_kernel n x))
                  ((5 # 1)%Q * (qpow (x * x) (2 * n) * qpow (piu_zz_poly4 x) (2 * n)))%Q).
  { unfold piu_zz_kernel.
    apply (qabs_div_pos ((5 # 1)%Q * (qpow (x * x) (2 * n) * qpow (piu_zz_poly4 x) (2 * n)))
                        (qpow ((5 # 1)%Q + x) (3 * n + 1)
                       * qpow ((5 # 1)%Q - x) (3 * n + 1))).
    - apply qleT_of_Qle.
      eapply Qle_trans;
        [ | apply (Qmult_le_compat_r (0 # 1) (5 # 1)
             (qpow (x * x) (2 * n) * qpow (piu_zz_poly4 x) (2 * n)));
            [ unfold Qle; cbn; lia | exact Hprod0 ] ].
      rewrite Qmult_0_l. apply Qle_refl.
    - apply qleT_of_Qle. exact HD1. }
  assert (HNBq : qleT ((5 # 1)%Q * (qpow (x * x) (2 * n) * qpow (piu_zz_poly4 x) (2 * n)))
                      ((Z.of_nat (2 ^ (37 * n)) # 1)%Q)).
  { assert (HNB2 : (((5 # 1)%Q * (qpow (x * x) (2 * n) * qpow (piu_zz_poly4 x) (2 * n))) <=
                   ((Z.of_nat (2 ^ (37 * n))) # 1)%Q)%Q).
    { pose proof (match (qeq_le_l ((1 # 1)%Q * ((Z.of_nat (2 ^ (10 * n + 3))) # 1))
                        ((Z.of_nat (2 ^ (10 * n + 3))) # 1)
                        (qeqT_intro _ _
                           (Qmult_1_l ((Z.of_nat (2 ^ (10 * n + 3))) # 1))))
                  as H0 in qleT c d return (c <= d)%Q with
                  | qleT_intro _ _ h => h end) as H1y.
      exact (Qle_trans ((5 # 1)%Q * (qpow (x * x) (2 * n) * qpow (piu_zz_poly4 x) (2 * n)))
                       ((1 # 1)%Q * ((Z.of_nat (2 ^ (10 * n + 3))) # 1))
                       ((Z.of_nat (2 ^ (37 * n))) # 1) HNB
             (Qle_trans ((1 # 1)%Q * ((Z.of_nat (2 ^ (10 * n + 3))) # 1))
                        ((Z.of_nat (2 ^ (10 * n + 3))) # 1)
                        ((Z.of_nat (2 ^ (37 * n))) # 1) H1y H37)). }
    apply qleT_of_Qle. exact HNB2. }
  eapply qleT_trans.
  - exact HkN.
  - exact HNBq.
Qed.

(* ------------------------------------------------------------------ *)
(* Exit three (nonzero transfer): a nonzero witness of A_0 transfers   *)
(* to a nonzero witness of b_n (b_n = (-1)^n A_0 / 2)                  *)
(* ------------------------------------------------------------------ *)

Theorem piu_zz_b_nonzero : forall n : nat,
  (qeqT (piu_zz_Aj n 0) (0 # 1)%Q -> Empty_set) ->
  (qeqT (piu_zz_bcoef n) (0 # 1)%Q -> Empty_set).
Proof.
  intros n Hne Hbc.
  pose proof (match Hbc as H0 in qeqT u v return (u == v)%Q with
              | qeqT_intro _ _ h => h end) as Hbc'.
  unfold piu_zz_bcoef in Hbc'.
  assert (Hfalse : False).
  { destruct (Qmult_integral _ _ Hbc') as [Hs0 | Hr0].
    - destruct (Nat.even n) eqn:Ev; unfold zz_sign in Hs0; rewrite Ev in Hs0.
      + vm_compute in Hs0. discriminate.
      + vm_compute in Hs0. discriminate.
    - destruct (Qmult_integral _ _ Hr0) as [HA0' | Hh0].
      + destruct (Hne (qeqT_intro (piu_zz_Aj n 0) (0 # 1)%Q HA0')).
      + vm_compute in Hh0. discriminate. }
  exact (False_rect Empty_set Hfalse).
Qed.

(* ------------------------------------------------------------------ *)
(* Numeric pins at n = 1 (vm_compute, concrete values)                 *)
(* ------------------------------------------------------------------ *)

Lemma piu_zz_bcoef_sample_n1 : qeqT (piu_zz_bcoef 1) ((1196 # 1)%Q).
Proof. apply qeqT_intro. vm_compute. reflexivity. Qed.

Lemma piu_zz_kernel_sample_n1 : qeqT (piu_zz_kernel 1 (1 # 1)%Q) ((5120 # 331776)%Q).
Proof. apply qeqT_intro. vm_compute. reflexivity. Qed.

Lemma piu_zz_kernel_pos_sample_n1 : QltT (0 # 1)%Q (piu_zz_kernel 1 (1 # 1)%Q).
Proof.
  apply (piu_zz_kernel_pos 1 (1 # 1)).
  - apply QltT_intro. unfold Qlt. cbn. lia.
  - apply QltT_intro. unfold Qlt. cbn. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Assumption audit: one Print Assumptions per named statement         *)
(* ------------------------------------------------------------------ *)

Print Assumptions qpow_one.
Print Assumptions qpow_nonneg.
Print Assumptions qpow_pos.
Print Assumptions qpow_le_mono.
Print Assumptions qplus_inv_r.
Print Assumptions qplus_pos_pos.
Print Assumptions qplus_pos_le.
Print Assumptions qsub_pos.
Print Assumptions qeq_le_l.
Print Assumptions qinv_pos.
Print Assumptions qinv_le_one.
Print Assumptions qabs_mult.
Print Assumptions qabs_le_bounds.
Print Assumptions qfive_add_ge.
Print Assumptions qfive_sub_ge.
Print Assumptions qabs_div_pos.
Print Assumptions qpow_qmake_nat.
Print Assumptions piu_zz_kernel_pos.
Print Assumptions piu_zz_kernel_size.
Print Assumptions piu_zz_b_nonzero.
Print Assumptions piu_zz_bcoef_sample_n1.
Print Assumptions piu_zz_kernel_sample_n1.
Print Assumptions piu_zz_kernel_pos_sample_n1.
