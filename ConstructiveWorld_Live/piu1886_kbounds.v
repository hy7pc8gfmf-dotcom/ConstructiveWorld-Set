(* ========================================================================= *)
(* Module   : piu1886_kbounds                                              *)
(* Mission. Q-layer closed-form bounds for the Niven alternating polynomial *)
(*          F = lw0_F (lw0_niven_f q b n) n: BF = |F(q)| <= kappa1 and      *)
(*          BFd = |F'(q)| <= kappa0 as finite sums of termwise absolute     *)
(*          lw0_z_lo values; plus the mirror bridge eval(D^k f, q) =        *)
(*          lw0_alt k * eval(D^k f, 0), the F derivative expansion,         *)
(*          positivity arms, kernel n_select pins.                          *)
(* Dependencies. Stdlib QArith Qabs Qminmax Lia ZArith Arith; landed        *)
(*          S01_BaseRing (Id, NatLe), S02_CauchyComplete (QleT', QeqT,      *)
(*          Qle_to_QleT', QleT'_to_Qle, qeq_imp_qeqT, qeqT_imp_qeq),        *)
(*          S03_QExp, LW0PiIrrational (lw0_F, lw0_F_eval_qsum, lw0_niven_f, *)
(*          lw0_niven_mirror, lw0_z_lo, lw0_qsum, lw0_alt family,           *)
(*          lw0_niven_deriv_conn_lo_ab, lw0_niven_deriv_zero_0_ab,          *)
(*          lw0_binom, lw0_ratio, lw0_pi_mono, lw0_pi_qminus_pow,           *)
(*          lw0_n_select, lw0_pi_d0_of, lw0_mul_comm, qpoly family).        *)
(* References. NsepBudgetVerify.v (header shape, tail audit style); the     *)
(*          statement inventory mirrors the same-stem Main-tree module,     *)
(*          every predicate recast into a decidable Set carrier, Qle to     *)
(*          QleT', Qeq to QeqT, nat order to NatLe, Z order to ZleT.        *)
(* Constructivity. Every statement is Set-sorted and extraction-safe;       *)
(*          proofs may reason in constructive Prop inside proof bodies.     *)
(*          Axiom-free, nothing conceded, no classical logic, no Qlt-       *)
(*          embedded sigT shape. Definitions are transparent; Qed serves    *)
(*          ordinary constructive proofs and the two pure Prop-proof        *)
(*          bridges piu1886_ZleT_lift/piu1886_ZleT_drop.                   *)
(* Build. rocq c -native-compiler no -q -Q <Set live tree root> ""         *)
(*          piu1886_kbounds.v, run in this directory; the audit tail       *)
(*          prints each theorem's assumptions, all "Closed under the global context". *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qminmax.
From Stdlib Require Import Lia ZArith Arith.Arith.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import LW0PiIrrational.

(* ---------- Section 1: finite-sum engine, triangle and termwise domination ---------- *)

Lemma piu1886_qsum_abs_le : forall (g : nat -> Q) (m : nat),
  QleT' (Qabs (lw0_qsum g m)) (lw0_qsum (fun i => Qabs (g i)) m).
Proof.
  intros g m. apply Qle_to_QleT'.
  induction m as [|m IH].
  - cbn [lw0_qsum]. apply Qle_refl.
  - cbn [lw0_qsum].
    apply (Qle_trans _ (Qabs (lw0_qsum g m) + Qabs (g (Datatypes.S m)))%Q).
    + apply Qabs_triangle.
    + apply Qplus_le_compat; [ exact IH | apply Qle_refl ].
Qed.

Lemma piu1886_qsum_le : forall (g h : nat -> Q) (m : nat),
  (forall i : nat, QleT' (g i) (h i)) ->
  QleT' (lw0_qsum g m) (lw0_qsum h m).
Proof.
  intros g h m H. apply Qle_to_QleT'.
  induction m as [|m IH].
  - cbn [lw0_qsum]. exact (QleT'_to_Qle _ _ (H 0%nat)).
  - cbn [lw0_qsum]. apply Qplus_le_compat.
    + exact IH.
    + exact (QleT'_to_Qle _ _ (H (Datatypes.S m))).
Qed.

Lemma piu1886_qsum_0_le : forall (g : nat -> Q) (m : nat),
  (forall i : nat, QleT' 0 (g i)) -> QleT' 0 (lw0_qsum g m).
Proof.
  intros g m H. apply Qle_to_QleT'.
  induction m as [|m IH].
  - cbn [lw0_qsum]. exact (QleT'_to_Qle _ _ (H 0%nat)).
  - cbn [lw0_qsum].
    replace 0%Q with (0 + 0)%Q by reflexivity.
    apply (Qplus_le_compat 0%Q (lw0_qsum g m) 0%Q (g (Datatypes.S m))).
    + exact IH.
    + exact (QleT'_to_Qle _ _ (H (Datatypes.S m))).
Qed.

(* ---------- Section 2: uniform q-endpoint mirror bridge (all k, both parities) ---------- *)

Lemma piu1886_niven_deriv_mirror_alt : forall (a : Z) (b : positive) (n k : nat),
  QeqT (qpoly_eval (qpoly_deriv_iter k (lw0_niven_f (a # b)%Q (Zpos b # 1)%Q n))
                   ((a # b)%Q))
       (lw0_alt k *
        qpoly_eval (qpoly_deriv_iter k (lw0_niven_f (a # b)%Q (Zpos b # 1)%Q n)) 0).
Proof.
  intros a b n k. apply qeq_imp_qeqT. unfold lw0_niven_f.
  rewrite (lw0_eval_deriv_iter_scalar k _
             (qpoly_mul (lw0_pi_mono n) (lw0_pi_qminus_pow (a # b)%Q n))
             ((a # b)%Q)).
  rewrite (lw0_eval_deriv_iter_scalar k _
             (qpoly_mul (lw0_pi_mono n) (lw0_pi_qminus_pow (a # b)%Q n)) 0).
  rewrite (lw0_niven_mirror (a # b)%Q n n k).
  rewrite (lw0_eval_iter_congr k
             (qpoly_mul (lw0_pi_qminus_pow (a # b)%Q n) (lw0_pi_mono n))
             (qpoly_mul (lw0_pi_mono n) (lw0_pi_qminus_pow (a # b)%Q n)) 0
             (fun i => lw0_mul_comm (lw0_pi_qminus_pow (a # b)%Q n)
                                    (lw0_pi_mono n) i)).
  ring.
Qed.

Lemma piu1886_alt_even1 : forall j : nat, QeqT (lw0_alt (2 * j)%nat) 1%Q.
Proof.
  intros j. apply qeq_imp_qeqT.
  replace (2 * j)%nat with (j + j)%nat by lia.
  apply lw0_alt_double.
Qed.

Lemma piu1886_alt_sq : forall k : nat, QeqT (lw0_alt k * lw0_alt k)%Q 1%Q.
Proof.
  intros k. apply qeq_imp_qeqT. destruct (Nat.even k) eqn:E.
  - rewrite (lw0_alt_even_val k E). ring.
  - rewrite (lw0_alt_odd_val k E). ring.
Qed.

Lemma piu1886_niven_deriv_even_q : forall (a : Z) (b : positive) (n j : nat),
  NatLe n (2 * j)%nat ->
  QeqT (qpoly_eval (qpoly_deriv_iter (2 * j) (lw0_niven_f (a # b)%Q (Zpos b # 1)%Q n))
                   ((a # b)%Q))
       (lw0_z_lo a (Zpos b) n (2 * j)%nat).
Proof.
  intros a b n j Hj. apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ (piu1886_niven_deriv_mirror_alt a b n (2 * j)%nat)).
  rewrite (qeqT_imp_qeq _ _ (piu1886_alt_even1 j)), Qmult_1_l.
  apply (lw0_niven_deriv_conn_lo_ab a b n (2 * j)%nat (NatLe_drop n (2 * j)%nat Hj)).
Qed.

Lemma piu1886_niven_deriv_odd_q : forall (a : Z) (b : positive) (n j : nat),
  NatLe n (Datatypes.S (2 * j))%nat ->
  QeqT (qpoly_eval (qpoly_deriv_iter (Datatypes.S (2 * j))
                   (lw0_niven_f (a # b)%Q (Zpos b # 1)%Q n)) ((a # b)%Q))
       (lw0_alt (Datatypes.S (2 * j)) *
        lw0_z_lo a (Zpos b) n (Datatypes.S (2 * j))%nat).
Proof.
  intros a b n j Hj. apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ (piu1886_niven_deriv_mirror_alt a b n (Datatypes.S (2 * j))%nat)).
  rewrite (lw0_niven_deriv_conn_lo_ab a b n (Datatypes.S (2 * j))%nat
             (NatLe_drop n (Datatypes.S (2 * j))%nat Hj)).
  reflexivity.
Qed.

Lemma piu1886_niven_deriv_even_q_zero : forall (a : Z) (b : positive) (n j : nat),
  NatLe (Datatypes.S (2 * j))%nat n ->
  QeqT (qpoly_eval (qpoly_deriv_iter (2 * j) (lw0_niven_f (a # b)%Q (Zpos b # 1)%Q n))
                   ((a # b)%Q))
       0%Q.
Proof.
  intros a b n j Hj. apply qeq_imp_qeqT.
  pose proof (NatLe_drop (Datatypes.S (2 * j))%nat n Hj) as Hle.
  rewrite (qeqT_imp_qeq _ _ (piu1886_niven_deriv_mirror_alt a b n (2 * j)%nat)).
  rewrite (qeqT_imp_qeq _ _ (piu1886_alt_even1 j)), Qmult_1_l.
  apply (lw0_niven_deriv_zero_0_ab a b n (2 * j)%nat). lia.
Qed.

Lemma piu1886_niven_deriv_odd_q_zero : forall (a : Z) (b : positive) (n j : nat),
  NatLe (Datatypes.S (Datatypes.S (2 * j)))%nat n ->
  QeqT (qpoly_eval (qpoly_deriv_iter (Datatypes.S (2 * j))
                   (lw0_niven_f (a # b)%Q (Zpos b # 1)%Q n)) ((a # b)%Q))
       0%Q.
Proof.
  intros a b n j Hj. apply qeq_imp_qeqT.
  pose proof (NatLe_drop (Datatypes.S (Datatypes.S (2 * j)))%nat n Hj) as Hle.
  assert (Hk : (Datatypes.S (2 * j) < n)%nat) by lia.
  rewrite (qeqT_imp_qeq _ _ (piu1886_niven_deriv_mirror_alt a b n (Datatypes.S (2 * j))%nat)).
  rewrite (lw0_niven_deriv_zero_0_ab a b n (Datatypes.S (2 * j))%nat Hk).
  ring.
Qed.

(* ---------- Section 3: F in derivative form, expansion as a finite sum ---------- *)

Lemma piu1886_eval_deriv_scalar : forall (a : Q) (p : qpoly) (x : Q),
  QeqT (qpoly_eval (qpoly_deriv (qpoly_scalar a p)) x)
       (a * qpoly_eval (qpoly_deriv p) x).
Proof.
  intros a p x. apply qeq_imp_qeqT.
  replace (qpoly_deriv (qpoly_scalar a p))
    with (qpoly_deriv_iter 1 (qpoly_scalar a p)) by reflexivity.
  rewrite (lw0_eval_deriv_iter_scalar 1 a p x). reflexivity.
Qed.

Lemma piu1886_deriv_F_eval_qsum : forall (f : qpoly) (J : nat) (x : Q),
  QeqT (qpoly_eval (qpoly_deriv (lw0_F f J)) x)
       (lw0_qsum (fun j : nat =>
          lw0_alt j * qpoly_eval (qpoly_deriv_iter (Datatypes.S (2 * j)) f) x) J).
Proof.
  intros f J x. apply qeq_imp_qeqT. induction J as [|J IH].
  - unfold lw0_F, lw0_F_aux. cbn [lw0_qsum].
    change (Datatypes.S (2 * 0))%nat with 1%nat.
    change (qpoly_deriv_iter 1 f) with (qpoly_deriv f).
    change (lw0_alt 0%nat) with 1%Q.
    rewrite (qeqT_imp_qeq _ _ (piu1886_eval_deriv_scalar 1%Q f x)). reflexivity.
  - unfold lw0_F. cbn [lw0_F_aux].
    change (lw0_F_aux f 1%Q J) with (lw0_F f J).
    rewrite (lw0_deriv_add_eval (lw0_F f J)
               (qpoly_scalar (1 * lw0_alt (Datatypes.S J))%Q
                  (qpoly_deriv_iter (2 * Datatypes.S J) f)) x).
    rewrite IH.
    rewrite (qeqT_imp_qeq _ _
               (piu1886_eval_deriv_scalar (1 * lw0_alt (Datatypes.S J))%Q
                  (qpoly_deriv_iter (2 * Datatypes.S J) f) x)).
    change (qpoly_deriv (qpoly_deriv_iter (2 * Datatypes.S J) f))
      with (qpoly_deriv_iter (Datatypes.S (2 * Datatypes.S J)) f).
    cbn [lw0_qsum]. ring.
Qed.

(* ---------- Section 4: kappa1/kappa0 closed forms (finite sums of termwise absolute values) ---------- *)

Definition piu1886_k1 (a : Z) (b : positive) (n : nat) : Q :=
  lw0_qsum (fun j : nat =>
    if Nat.leb n (2 * j)
    then Qabs (lw0_z_lo a (Zpos b) n (2 * j))
    else (0 # 1)%Q) n.

Definition piu1886_k0 (a : Z) (b : positive) (n : nat) : Q :=
  lw0_qsum (fun j : nat =>
    if Nat.leb n (Datatypes.S (2 * j))
    then Qabs (lw0_z_lo a (Zpos b) n (Datatypes.S (2 * j)))
    else (0 # 1)%Q) n.

(* ---------- Section 5: alternating-coefficient absolute-value bridges ---------- *)

Lemma piu1886_Qabs_1 : QeqT (Qabs 1%Q) 1%Q.
Proof. apply qeq_imp_qeqT. reflexivity. Qed.

Lemma piu1886_Qabs_alt_mul : forall (j : nat) (z : Q),
  QeqT (Qabs (lw0_alt j * z)) (Qabs z).
Proof.
  intros j z. apply qeq_imp_qeqT. rewrite Qabs_Qmult.
  destruct (Nat.even j) eqn:Ej.
  - rewrite (lw0_alt_even_val j Ej), (qeqT_imp_qeq _ _ (piu1886_Qabs_1)), Qmult_1_l.
    reflexivity.
  - rewrite (lw0_alt_odd_val j Ej).
    replace (Qabs (-1%Q)) with (1%Q) by reflexivity.
    apply Qmult_1_l.
Qed.

Lemma piu1886_Qabs_alt2_mul : forall (k l : nat) (z : Q),
  QeqT (Qabs (lw0_alt k * (lw0_alt l * z))) (Qabs z).
Proof.
  intros k l z. apply qeq_imp_qeqT.
  rewrite <- (qeqT_imp_qeq _ _ (piu1886_Qabs_alt_mul l z)).
  apply (qeqT_imp_qeq _ _ (piu1886_Qabs_alt_mul k (lw0_alt l * z)%Q)).
Qed.

(* ---------- Section 6: the two main theorems, BF <= kappa1 and BFd <= kappa0 ---------- *)

Theorem piu1886_bf_le_k1 : forall (a : Z) (b : positive) (n : nat),
  QleT' (Qabs (qpoly_eval (lw0_F (lw0_niven_f (a # b)%Q (Zpos b # 1)%Q n) n)
                           ((a # b)%Q)))
        (piu1886_k1 a b n).
Proof.
  intros a b n. unfold piu1886_k1. apply Qle_to_QleT'.
  rewrite (lw0_F_eval_qsum (lw0_niven_f (a # b)%Q (Zpos b # 1)%Q n) n ((a # b)%Q)).
  apply (Qle_trans _ (lw0_qsum (fun j : nat =>
           Qabs (lw0_alt j * qpoly_eval
                   (qpoly_deriv_iter (2 * j)%nat
                      (lw0_niven_f (a # b)%Q (Zpos b # 1)%Q n)) ((a # b)%Q))) n)).
  - exact (QleT'_to_Qle _ _
             (piu1886_qsum_abs_le
                (fun j : nat => lw0_alt j * qpoly_eval
                   (qpoly_deriv_iter (2 * j)%nat
                      (lw0_niven_f (a # b)%Q (Zpos b # 1)%Q n)) ((a # b)%Q)) n)).
  - apply QleT'_to_Qle. apply piu1886_qsum_le. intros i. cbn beta.
    destruct (Nat.leb n (2 * i)) eqn:Ei.
    + apply Qle_to_QleT'. apply Nat.leb_le in Ei.
      rewrite (qeqT_imp_qeq _ _
                 (piu1886_Qabs_alt_mul i
                    (qpoly_eval (qpoly_deriv_iter (2 * i)%nat
                                   (lw0_niven_f (a # b)%Q (Zpos b # 1)%Q n))
                                ((a # b)%Q)))).
      rewrite (qeqT_imp_qeq _ _
                 (piu1886_niven_deriv_even_q a b n i (NatLe_lift n (2 * i)%nat Ei))).
      apply Qle_refl.
    + apply Qle_to_QleT'. apply Nat.leb_gt in Ei.
      rewrite (qeqT_imp_qeq _ _
                 (piu1886_Qabs_alt_mul i
                    (qpoly_eval (qpoly_deriv_iter (2 * i)%nat
                                   (lw0_niven_f (a # b)%Q (Zpos b # 1)%Q n))
                                ((a # b)%Q)))).
      assert (Hs : NatLe (Datatypes.S (2 * i)) n) by (apply NatLe_lift; lia).
      rewrite (qeqT_imp_qeq _ _
                 (piu1886_niven_deriv_even_q_zero a b n i Hs)).
      replace (Qabs 0%Q) with (0%Q) by reflexivity. apply Qle_refl.
Qed.

Theorem piu1886_bfd_le_k0 : forall (a : Z) (b : positive) (n : nat),
  QleT' (Qabs (qpoly_eval (qpoly_deriv
                   (lw0_F (lw0_niven_f (a # b)%Q (Zpos b # 1)%Q n) n))
                   ((a # b)%Q)))
        (piu1886_k0 a b n).
Proof.
  intros a b n. unfold piu1886_k0. apply Qle_to_QleT'.
  rewrite (qeqT_imp_qeq _ _ (piu1886_deriv_F_eval_qsum
             (lw0_niven_f (a # b)%Q (Zpos b # 1)%Q n) n ((a # b)%Q))).
  apply (Qle_trans _ (lw0_qsum (fun j : nat =>
           Qabs (lw0_alt j * qpoly_eval
                   (qpoly_deriv_iter (Datatypes.S (2 * j))%nat
                      (lw0_niven_f (a # b)%Q (Zpos b # 1)%Q n)) ((a # b)%Q))) n)).
  - exact (QleT'_to_Qle _ _
             (piu1886_qsum_abs_le
                (fun j : nat => lw0_alt j * qpoly_eval
                   (qpoly_deriv_iter (Datatypes.S (2 * j))%nat
                      (lw0_niven_f (a # b)%Q (Zpos b # 1)%Q n)) ((a # b)%Q)) n)).
  - apply QleT'_to_Qle. apply piu1886_qsum_le. intros i. cbn beta.
    destruct (Nat.leb n (Datatypes.S (2 * i))) eqn:Ei.
    + apply Qle_to_QleT'. apply Nat.leb_le in Ei.
      rewrite (qeqT_imp_qeq _ _
                 (piu1886_niven_deriv_odd_q a b n i
                    (NatLe_lift n (Datatypes.S (2 * i))%nat Ei))).
      rewrite (qeqT_imp_qeq _ _
                 (piu1886_Qabs_alt2_mul i (Datatypes.S (2 * i))%nat
                    (lw0_z_lo a (Zpos b) n (Datatypes.S (2 * i))%nat))).
      apply Qle_refl.
    + apply Qle_to_QleT'. apply Nat.leb_gt in Ei.
      rewrite (qeqT_imp_qeq _ _
                 (piu1886_Qabs_alt_mul i
                    (qpoly_eval (qpoly_deriv_iter (Datatypes.S (2 * i))%nat
                                   (lw0_niven_f (a # b)%Q (Zpos b # 1)%Q n))
                                ((a # b)%Q)))).
      assert (Hs : NatLe (Datatypes.S (Datatypes.S (2 * i))) n)
        by (apply NatLe_lift; lia).
      rewrite (qeqT_imp_qeq _ _
                 (piu1886_niven_deriv_odd_q_zero a b n i Hs)).
      replace (Qabs 0%Q) with (0%Q) by reflexivity. apply Qle_refl.
Qed.

(* ---------- Section 7: positivity arms ---------- *)

Theorem piu1886_k1_pos : forall (a : Z) (b : positive) (n : nat),
  QleT' 0 (piu1886_k1 a b n).
Proof.
  intros a b n. unfold piu1886_k1. apply Qle_to_QleT'.
  apply QleT'_to_Qle. apply piu1886_qsum_0_le.
  intros i. cbn beta.
  destruct (Nat.leb n (2 * i)).
  - apply Qle_to_QleT'. apply Qabs_nonneg.
  - apply Qle_to_QleT'. unfold Qle. cbn [Qnum Qden]. lia.
Qed.

Theorem piu1886_k0_pos : forall (a : Z) (b : positive) (n : nat),
  QleT' 0 (piu1886_k0 a b n).
Proof.
  intros a b n. unfold piu1886_k0. apply Qle_to_QleT'.
  apply QleT'_to_Qle. apply piu1886_qsum_0_le.
  intros i. cbn beta.
  destruct (Nat.leb n (Datatypes.S (2 * i))).
  - apply Qle_to_QleT'. apply Qabs_nonneg.
  - apply Qle_to_QleT'. unfold Qle. cbn [Qnum Qden]. lia.
Qed.

(* ---------- Section 8: the local Z-order carrier, closed terms, a-monotonicity ---------- *)

Definition piu1886_ZleT (x y : Z) : Set := Id (Z.leb x y) true.

Lemma piu1886_ZleT_lift : forall x y : Z, (x <= y)%Z -> piu1886_ZleT x y.
Proof.
  intros x y H. unfold piu1886_ZleT.
  destruct (Z.leb x y) eqn:E.
  - reflexivity.
  - exfalso. apply (proj1 (Z.leb_gt x y)) in E. lia.
Qed.

Lemma piu1886_ZleT_drop : forall x y : Z, piu1886_ZleT x y -> (x <= y)%Z.
Proof.
  intros x y H. unfold piu1886_ZleT in H.
  destruct (Z.leb x y) eqn:E; [ | inversion H ].
  apply (proj1 (Z.leb_le x y)). exact E.
Qed.

Lemma piu1886_Qle_make_le : forall (u v : Z),
  QleT' (u # 1)%Q (v # 1)%Q -> piu1886_ZleT u v.
Proof.
  intros u v H. apply piu1886_ZleT_lift.
  pose proof (QleT'_to_Qle _ _ H) as Hq.
  unfold Qle in Hq. cbn in Hq. lia.
Qed.

Lemma piu1886_le_Qle_make : forall (u v : Z),
  piu1886_ZleT u v -> QleT' (u # 1)%Q (v # 1)%Q.
Proof.
  intros u v H. apply Qle_to_QleT'.
  pose proof (piu1886_ZleT_drop u v H) as Hz.
  unfold Qle. cbn. lia.
Qed.

Lemma piu1886_Qle_make_0 : forall (u : Z),
  piu1886_ZleT 0 u -> QleT' 0%Q (u # 1)%Q.
Proof.
  intros u H. apply Qle_to_QleT'.
  pose proof (piu1886_ZleT_drop 0 u H) as Hz.
  unfold Qle. cbn. lia.
Qed.

Definition piu1886_wbf_term (a : Z) (b : positive) (n j : nat) : Q :=
  if Nat.leb n (2 * j)
  then ((Z.of_nat (lw0_binom n (2 * j - n)) * Zpower_nat a (2 * n - 2 * j)
         * Zpower_nat (Z.pos b) (2 * j - n)
         * Z.of_nat (lw0_ratio n (2 * j))) # 1)%Q
  else (0 # 1)%Q.

Definition piu1886_wbfd_term (a : Z) (b : positive) (n j : nat) : Q :=
  if Nat.leb n (Datatypes.S (2 * j))
  then ((Z.of_nat (lw0_binom n (Datatypes.S (2 * j) - n))
         * Zpower_nat a (2 * n - Datatypes.S (2 * j))
         * Zpower_nat (Z.pos b) (Datatypes.S (2 * j) - n)
         * Z.of_nat (lw0_ratio n (Datatypes.S (2 * j)))) # 1)%Q
  else (0 # 1)%Q.

Lemma piu1886_Zmul_nonneg : forall (x y : Z),
  piu1886_ZleT 0 x -> piu1886_ZleT 0 y -> piu1886_ZleT 0 (x * y)%Z.
Proof.
  intros x y Hx Hy. apply piu1886_ZleT_lift.
  pose proof (piu1886_ZleT_drop 0 x Hx) as Hx'.
  pose proof (piu1886_ZleT_drop 0 y Hy) as Hy'.
  destruct y as [|y'|y'].
  - simpl. lia.
  - destruct x as [|x'|x'].
    + simpl. lia.
    + simpl. lia.
    + simpl in Hx'. lia.
  - simpl in Hy'. lia.
Qed.

Lemma piu1886_Zpower_nat_pos : forall (x : Z) (m : nat),
  piu1886_ZleT 0 x -> piu1886_ZleT 0 (Zpower_nat x m).
Proof.
  intros x m H. pose proof (piu1886_ZleT_drop 0 x H) as Hx.
  induction m as [|m IH].
  - apply piu1886_ZleT_lift. rewrite Zpower_nat_0_r. lia.
  - apply piu1886_ZleT_lift. rewrite Zpower_nat_succ_r.
    exact (piu1886_ZleT_drop 0 (x * Zpower_nat x m)%Z
             (piu1886_Zmul_nonneg x (Zpower_nat x m) H IH)).
Qed.

Lemma piu1886_Zpower_nat_mono : forall (x y : Z) (m : nat),
  piu1886_ZleT 0 x -> piu1886_ZleT x y ->
  piu1886_ZleT (Zpower_nat x m) (Zpower_nat y m).
Proof.
  intros x y m H0 Hxy.
  pose proof (piu1886_ZleT_drop 0 x H0) as Hx0.
  pose proof (piu1886_ZleT_drop x y Hxy) as Hxy'.
  induction m as [|m IH].
  - apply piu1886_ZleT_lift. rewrite Zpower_nat_0_r, Zpower_nat_0_r. lia.
  - apply piu1886_ZleT_lift.
    rewrite (Zpower_nat_succ_r m x), (Zpower_nat_succ_r m y).
    apply (Z.le_trans _ (y * Zpower_nat x m)%Z).
    + apply Zmult_le_compat_r;
        [ exact Hxy'
        | exact (piu1886_ZleT_drop 0 (Zpower_nat x m)
                   (piu1886_Zpower_nat_pos x m H0)) ].
    + apply Zmult_le_compat_l; [ exact (piu1886_ZleT_drop _ _ IH) | lia ].
Qed.

Lemma piu1886_wbf_term_mono : forall (a a' : Z) (b : positive) (n j : nat),
  piu1886_ZleT 0 a -> piu1886_ZleT a a' ->
  QleT' (piu1886_wbf_term a b n j) (piu1886_wbf_term a' b n j).
Proof.
  intros a a' b n j H0 Hle. unfold piu1886_wbf_term.
  destruct (Nat.leb n (2 * j)).
  - apply Qle_to_QleT'.
    pose proof (piu1886_ZleT_drop 0 a H0) as Hx0.
    pose proof (piu1886_ZleT_drop a a' Hle) as Hxy.
    assert (Hbp : (0 < Z.pos b)%Z) by (destruct b; simpl; lia).
    pose proof (piu1886_Zpower_nat_pos (Z.pos b) (2 * j - n)%nat
                  (piu1886_ZleT_lift 0 (Z.pos b) (Z.lt_le_incl 0 (Z.pos b) Hbp))) as HbnT.
    pose proof (piu1886_ZleT_drop 0 (Zpower_nat (Z.pos b) (2 * j - n)%nat) HbnT) as Hbn.
    unfold Qle. cbn [Qnum Qden].
    apply Zmult_le_compat_r; [ | lia ].
    apply Zmult_le_compat_r; [ | lia ].
    apply Zmult_le_compat_r; [ | exact Hbn ].
    apply Zmult_le_compat_l;
      [ exact (piu1886_ZleT_drop (Zpower_nat a (2 * n - 2 * j))
                 (Zpower_nat a' (2 * n - 2 * j))
                 (piu1886_Zpower_nat_mono a a' (2 * n - 2 * j)%nat H0 Hle))
      | lia ].
  - apply Qle_to_QleT'. apply Qle_refl.
Qed.

Lemma piu1886_wbfd_term_mono : forall (a a' : Z) (b : positive) (n j : nat),
  piu1886_ZleT 0 a -> piu1886_ZleT a a' ->
  QleT' (piu1886_wbfd_term a b n j) (piu1886_wbfd_term a' b n j).
Proof.
  intros a a' b n j H0 Hle. unfold piu1886_wbfd_term.
  destruct (Nat.leb n (Datatypes.S (2 * j))).
  - apply Qle_to_QleT'.
    pose proof (piu1886_ZleT_drop 0 a H0) as Hx0.
    pose proof (piu1886_ZleT_drop a a' Hle) as Hxy.
    assert (Hbp : (0 < Z.pos b)%Z) by (destruct b; simpl; lia).
    pose proof (piu1886_Zpower_nat_pos (Z.pos b) (Datatypes.S (2 * j) - n)%nat
                  (piu1886_ZleT_lift 0 (Z.pos b) (Z.lt_le_incl 0 (Z.pos b) Hbp))) as HbnT.
    pose proof (piu1886_ZleT_drop 0 (Zpower_nat (Z.pos b) (Datatypes.S (2 * j) - n)%nat)
                  HbnT) as Hbn.
    unfold Qle. cbn [Qnum Qden].
    apply Zmult_le_compat_r; [ | lia ].
    apply Zmult_le_compat_r; [ | lia ].
    apply Zmult_le_compat_r; [ | exact Hbn ].
    apply Zmult_le_compat_l;
      [ exact (piu1886_ZleT_drop (Zpower_nat a (2 * n - Datatypes.S (2 * j)))
                 (Zpower_nat a' (2 * n - Datatypes.S (2 * j)))
                 (piu1886_Zpower_nat_mono a a'
                    (2 * n - Datatypes.S (2 * j))%nat H0 Hle))
      | lia ].
  - apply Qle_to_QleT'. apply Qle_refl.
Qed.

Theorem piu1886_wbf_qsum_mono : forall (a a' : Z) (b : positive) (n : nat),
  piu1886_ZleT 0 a -> piu1886_ZleT a a' ->
  QleT' (lw0_qsum (piu1886_wbf_term a b n) n)
        (lw0_qsum (piu1886_wbf_term a' b n) n).
Proof.
  intros a a' b n H0 Hle.
  apply (piu1886_qsum_le _ _ _
           (fun i => piu1886_wbf_term_mono a a' b n i H0 Hle)).
Qed.

Theorem piu1886_wbfd_qsum_mono : forall (a a' : Z) (b : positive) (n : nat),
  piu1886_ZleT 0 a -> piu1886_ZleT a a' ->
  QleT' (lw0_qsum (piu1886_wbfd_term a b n) n)
        (lw0_qsum (piu1886_wbfd_term a' b n) n).
Proof.
  intros a a' b n H0 Hle.
  apply (piu1886_qsum_le _ _ _
           (fun i => piu1886_wbfd_term_mono a a' b n i H0 Hle)).
Qed.

(* ---------- Section 9: kernel n_select instantiations of the main theorems ---------- *)

Theorem piu1886_bf_le_k1_nsel : forall (a : Z) (b : positive),
  QleT' (Qabs (qpoly_eval
           (lw0_F (lw0_niven_f (a # b)%Q (Zpos b # 1)%Q
                    (lw0_n_select (10 * lw0_pi_d0_of (Zpos b # 1)%Q) 0 + 1)%nat)
                  (lw0_n_select (10 * lw0_pi_d0_of (Zpos b # 1)%Q) 0 + 1)%nat)
           ((a # b)%Q)))
        (piu1886_k1 a b (lw0_n_select (10 * lw0_pi_d0_of (Zpos b # 1)%Q) 0 + 1)%nat).
Proof. intros a b. apply piu1886_bf_le_k1. Qed.

Theorem piu1886_bfd_le_k0_nsel : forall (a : Z) (b : positive),
  QleT' (Qabs (qpoly_eval (qpoly_deriv
           (lw0_F (lw0_niven_f (a # b)%Q (Zpos b # 1)%Q
                    (lw0_n_select (10 * lw0_pi_d0_of (Zpos b # 1)%Q) 0 + 1)%nat)
                  (lw0_n_select (10 * lw0_pi_d0_of (Zpos b # 1)%Q) 0 + 1)%nat))
           ((a # b)%Q)))
        (piu1886_k0 a b (lw0_n_select (10 * lw0_pi_d0_of (Zpos b # 1)%Q) 0 + 1)%nat).
Proof. intros a b. apply piu1886_bfd_le_k0. Qed.

(* ---------- Assumption audit: one line per theorem ---------- *)

Print Assumptions piu1886_bf_le_k1.
Print Assumptions piu1886_bfd_le_k0.
Print Assumptions piu1886_k1_pos.
Print Assumptions piu1886_k0_pos.
Print Assumptions piu1886_wbf_qsum_mono.
Print Assumptions piu1886_wbfd_qsum_mono.
Print Assumptions piu1886_bf_le_k1_nsel.
Print Assumptions piu1886_bfd_le_k0_nsel.
