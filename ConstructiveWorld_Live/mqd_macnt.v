(* ========================================================================== *)
(* Module   : mqd_macnt                                                       *)
(* Mission.  Q-layer Bernoulli power lower bound and the Doeblin-bound        *)
(*            unboundedness theorem (mqd_pow, mqd_invSN, mqd_bernoulli_lower, *)
(*            mqd_bernoulli_lowerT, mqd_shrink_key, mqd_witness_bounds),      *)
(*            plus the counting companion of the binary search: evaluation-  *)
(*            count upper bounds and the Q-selector instance (macnt_bsearch,  *)
(*            macnt_bsearch_result, macnt_bsearch_c_le, macnt_win_count,      *)
(*            macnt_sel_accounts_count), each with PA Closed faces.           *)
(* Source.   ConstructiveWorld_Live/UpAblMetaEngine.v L4089-L4434 and         *)
(*            L5353-L5458, verbatim (all fixes included; statements and      *)
(*            proof bodies unedited).                                         *)
(* Dependencies. S01_BaseRing S02_CauchyComplete S03_QExp S04_RealExpLogConv  *)
(*            S07_RealSetoidExpLog S08_RealMainlineDPO UpReqExpPos            *)
(*            UpAblZposReal UpReqMixLogE UpReqMixLogA.                        *)
(* Constructivity. Statements are Set-carried: QleT/QleT'/QltT are Id/Or      *)
(*            Set faces on Q booleans; mqd_q_doeblin_bound_unbounded is       *)
(*            informative (Defined, sigT witness); the selector/count         *)
(*            macnt theorems carry informative equality and count faces;      *)
(*            Qed only on pure proof bridges.                                 *)
(* Custodian. Leafification seat for the mqd_macnt leaf; canonical anchors    *)
(*            mqd_pow mqd_invSN mqd_bernoulli_lower mqd_bernoulli_lowerT      *)
(*            mqd_shrink_key mqd_witness_bounds                               *)
(*            mqd_q_doeblin_bound_unbounded macnt_bsearch                     *)
(*            macnt_bsearch_result macnt_bsearch_c_le macnt_win_count         *)
(*            macnt_sel_accounts_count.                                       *)
(* Build.    rocq c -native-compiler no -q -Q ConstructiveWorld_Live ""       *)
(*            mqd_macnt.v (cpu_guard wrapped, born-in-place).                 *)
(* ========================================================================== *)
(* ---- Q-layer Bernoulli power lower bound and the Doeblin-bound unboundedness theorem ---- *)
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import UpReqMixLogE.
From Stdlib Require Import QArith.QArith QArith.Qminmax ZArith.ZArith
               Arith.Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import micromega.Lqa.

Local Open Scope Q_scope.

Fixpoint mqd_pow (w : Q) (k : nat) : Q :=
  match k with
  | O => 1
  | Datatypes.S m => w * mqd_pow w m
  end.

Definition mqd_invSN (n : nat) : Q := (1 # Pos.of_nat (Datatypes.S n))%Q.

Lemma mqd_znat_le_posS : forall n : nat,
  (Z.of_nat n <= Z.pos (Pos.of_nat (Datatypes.S n)))%Z.
Proof.
  intro n. induction n as [| m IH].
  - change (Z.of_nat 0) with 0%Z.
    apply Z.lt_le_incl. apply Pos2Z.pos_is_pos.
  - rewrite Nat2Z.inj_succ.
    replace (Z.pos (Pos.of_nat (Datatypes.S (Datatypes.S m))))
      with (Z.pos (Pos.succ (Pos.of_nat (Datatypes.S m)))) by reflexivity.
    rewrite Pos2Z.inj_succ. lia.
Qed.

Lemma mqd_invSN_pos : forall n : nat, Qlt 0 (mqd_invSN n).
Proof.
  intro n. unfold mqd_invSN, Qlt. cbn [Qnum Qden].
  
  
  
  rewrite Z.mul_0_l, Z.mul_1_l.
  exact (Pos2Z.is_pos 1%positive).
Qed.

Lemma mqd_invSN_le1 : forall n : nat, Qle (mqd_invSN n) 1.
Proof.
  intro n. unfold mqd_invSN, Qle. cbn [Qnum Qden].
  
  
  
  rewrite !Z.mul_1_l.
  apply (proj2 (Z.le_succ_l 0 (Z.pos (Pos.of_nat (Datatypes.S n))))).
  apply Pos2Z.is_pos.
Qed.

Lemma mqd_kQ_inv_le : forall n : nat,
  Qle (mixe_qofnat n * mqd_invSN n) 1.
Proof.
  intro n. unfold mqd_invSN, Qle, Qmult, mixe_qofnat. cbn [Qnum Qden].
  rewrite Pos.mul_1_l.
  
  
  
  rewrite !Z.mul_1_r, Z.mul_1_l.
  exact (mqd_znat_le_posS n).
Qed.

Lemma mqd_bernoulli_lower : forall (x : Q) (n : nat),
  Qle 0 x -> Qle x 1 ->
  Qle (1 - mixe_qofnat n * x) (mqd_pow (1 - x) n).
Proof.
  intros x n Hx0 Hx1.
  assert (Hmx : Qle 0 (1 - x)) by exact (QleT'_to_Qle _ _ (mixe_sub_nonneg x Hx1)).
  induction n as [| n IH].
  - apply QleT'_to_Qle.
    apply (mixe_qle_eq_l (1 - mixe_qofnat 0 * x) 1 1).
    + change (mixe_qofnat 0) with 0%Q. ring.
    + apply Qle_refl.
  - cbn [mqd_pow].
    assert (Hk0 : Qle 0 (mixe_qofnat n)) by exact (QleT'_to_Qle _ _ (mixe_qofnat_nonneg n)).
    assert (Hxx : Qle 0 (mixe_qofnat n * x * x))
      by exact (QleT'_to_Qle _ _
            (mixe_qmult_nonneg (mixe_qofnat n * x) x
               (QleT'_to_Qle _ _
                  (mixe_qmult_nonneg (mixe_qofnat n) x Hk0 Hx0))
               Hx0)).
    
    assert (Hstep1 : Qle (1 - (1 + mixe_qofnat n) * x)
                         ((1 - (1 + mixe_qofnat n) * x)
                            + mixe_qofnat n * x * x))
      by lra.
    assert (Hstep2 : ((1 - (1 + mixe_qofnat n) * x)
                        + mixe_qofnat n * x * x)
                     == ((1 - x) * (1 - mixe_qofnat n * x))) by ring.
    assert (HBD : Qle (1 - (1 + mixe_qofnat n) * x)
                      ((1 - x) * (1 - mixe_qofnat n * x)))
      by exact (QleT'_to_Qle _ _ (mixe_qle_eq_r _ _ _ Hstep1 Hstep2)).
    assert (Hstep3 : Qle ((1 - x) * (1 - mixe_qofnat n * x))
                          ((1 - x) * mqd_pow (1 - x) n))
      by exact (QleT'_to_Qle _ _
            (mixe_qmult_le_l (1 - x) (1 - mixe_qofnat n * x)
               (mqd_pow (1 - x) n) Hmx IH)).
    apply QleT'_to_Qle.
    apply (mixe_qle_eq_l (1 - mixe_qofnat (Datatypes.S n) * x)
             (1 - (1 + mixe_qofnat n) * x)
             ((1 - x) * mqd_pow (1 - x) n)).
    + rewrite (mixe_qofnat_S n). ring.
    + exact (Qle_trans _ _ _ HBD Hstep3).
Qed.

Lemma mqd_bernoulli_lowerT : forall (x : Q) (n : nat),
  QleT' 0 x -> QleT' x 1 ->
  QleT' (1 - mixe_qofnat n * x) (mqd_pow (1 - x) n).
Proof.
  intros x n Hx0 Hx1. apply Qle_to_QleT'.
  exact (mqd_bernoulli_lower x n
           (QleT'_to_Qle 0 x Hx0) (QleT'_to_Qle x 1 Hx1)).
Qed.

Lemma mqd_bern_complement : forall (w : Q) (k : nat),
  QleT' 0 w -> QleT' w 1 ->
  QleT' (mixe_qpow (1 - w) k * (1 + mixe_qofnat k * w)) 1.
Proof.
  intros w k Hw0 Hw1.
  exact (mixe_bern_sharp w k
           (QleT'_to_Qle 0 w Hw0) (QleT'_to_Qle w 1 Hw1)).
Qed.

Lemma mqd_shrink_key : forall (N : nat) (lo r : Q),
  Qlt 0 lo -> Qlt lo 1 -> Qlt 0 (1 - r) ->
  Qle lo ((1 - r) * mqd_invSN N) ->
  Qlt (mixe_qofnat N * (lo * lo)) (1 - r).
Proof.
  intros N lo r Hlo Hlo1 Hrp Hle.
  assert (Hlp : Qle 0 lo) by exact (Qlt_le_weak 0 lo Hlo).
  assert (Hu : Qlt 0 ((1 - r) * mqd_invSN N)).
  { apply QltT_to_Qlt.
    apply (mixe_qlt_eq_l 0 (0 * mqd_invSN N) ((1 - r) * mqd_invSN N)).
    - ring.
    - exact (Qmult_lt_compat_r 0 (1 - r) (mqd_invSN N)
               (mqd_invSN_pos N) Hrp). }
  assert (Hs1 : Qle (lo * lo) (lo * ((1 - r) * mqd_invSN N)))
    by exact (QleT'_to_Qle _ _
            (mixe_qmult_le_l lo lo ((1 - r) * mqd_invSN N) Hlp Hle)).
  assert (Hs2 : Qlt (lo * ((1 - r) * mqd_invSN N))
                    ((1 - r) * mqd_invSN N)).
  { apply QltT_to_Qlt.
    apply (mixe_qlt_eq_r (1 * ((1 - r) * mqd_invSN N))
             ((1 - r) * mqd_invSN N) (lo * ((1 - r) * mqd_invSN N))).
    - ring.
    - exact (Qmult_lt_compat_r lo 1 ((1 - r) * mqd_invSN N) Hu Hlo1). }
  assert (Hs3 : Qlt (lo * lo) ((1 - r) * mqd_invSN N))
    by exact (Qle_lt_trans _ _ _ Hs1 Hs2).
  destruct N as [| m].
  - apply QltT_to_Qlt.
    apply (mixe_qlt_eq_l (mixe_qofnat 0 * (lo * lo)) 0 (1 - r)).
    + change (mixe_qofnat 0) with 0%Q. ring.
    + exact Hrp.
  - assert (HkQpos : Qlt 0 (mixe_qofnat (Datatypes.S m))).
    { pose proof (QleT'_to_Qle _ _ (mixe_qofnat_nonneg m)) as Hmn.
      apply QltT_to_Qlt.
    apply (mixe_qlt_eq_r (1 + mixe_qofnat m)
               (mixe_qofnat (Datatypes.S m)) 0).
      - exact (Qeq_sym (mixe_qofnat (Datatypes.S m))
                 (1 + mixe_qofnat m) (mixe_qofnat_S m)).
      - lra. }
    assert (Hs4 : Qle (mixe_qofnat (Datatypes.S m)
                         * ((1 - r) * mqd_invSN (Datatypes.S m)))
                      (1 - r)).
    { apply QleT'_to_Qle.
      apply (mixe_qle_eq_l
               (mixe_qofnat (Datatypes.S m)
                  * ((1 - r) * mqd_invSN (Datatypes.S m)))
               (mixe_qofnat (Datatypes.S m)
                  * mqd_invSN (Datatypes.S m) * (1 - r))
               (1 - r)).
      - ring.
      - apply QleT'_to_Qle.
        apply (mixe_qle_eq_r
                 (mixe_qofnat (Datatypes.S m)
                    * mqd_invSN (Datatypes.S m) * (1 - r))
                 (1 * (1 - r)) (1 - r)).
        + exact (Qmult_le_compat_r (mixe_qofnat (Datatypes.S m)
                        * mqd_invSN (Datatypes.S m)) 1 (1 - r)
                        (mqd_kQ_inv_le (Datatypes.S m))
                        (Qlt_le_weak 0 (1 - r) Hrp)).
        + ring. }
    assert (Hs5 : Qlt (mixe_qofnat (Datatypes.S m) * (lo * lo))
                      (mixe_qofnat (Datatypes.S m)
                         * ((1 - r) * mqd_invSN (Datatypes.S m)))).
    { apply QltT_to_Qlt.
      apply (mixe_qlt_eq_l
               (mixe_qofnat (Datatypes.S m) * (lo * lo))
               ((lo * lo) * mixe_qofnat (Datatypes.S m))
               (mixe_qofnat (Datatypes.S m)
                  * ((1 - r) * mqd_invSN (Datatypes.S m)))).
      - ring.
      - apply QltT_to_Qlt.
        apply (mixe_qlt_eq_r
                 (((1 - r) * mqd_invSN (Datatypes.S m))
                    * mixe_qofnat (Datatypes.S m))
                 (mixe_qofnat (Datatypes.S m)
                    * ((1 - r) * mqd_invSN (Datatypes.S m)))
                 ((lo * lo) * mixe_qofnat (Datatypes.S m))).
        + ring.
        + exact (Qmult_lt_compat_r (lo * lo)
                   ((1 - r) * mqd_invSN (Datatypes.S m))
                   (mixe_qofnat (Datatypes.S m)) HkQpos Hs3). }
    exact (Qlt_le_trans _ _ _ Hs5 Hs4).
Qed.

Lemma mqd_witness_bounds : forall (N : nat) (lo0 r : Q),
  Qlt 0 lo0 -> Qlt 0 r -> Qlt r 1 ->
  Qlt 0 (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N))
  /\ Qlt (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N)) lo0
  /\ Qlt (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N)) 1.
Proof.
  intros N lo0 r Hlo0 Hr0 Hr1.
  assert (Hrp : Qlt 0 (1 - r)) by lra.
  assert (Hhalf : Qlt 0 (1 # 2)%Q) by lra.
  assert (Hr1l : Qlt (1 - r) 1) by lra.
  assert (Ha : Qlt 0 (lo0 * (1 # 2)%Q)).
  { apply QltT_to_Qlt.
    apply (mixe_qlt_eq_l 0 (0 * (1 # 2)%Q) (lo0 * (1 # 2)%Q)).
    - ring.
    - exact (Qmult_lt_compat_r 0 lo0 (1 # 2)%Q Hhalf Hlo0). }
  assert (Hu : Qlt 0 ((1 - r) * mqd_invSN N)).
  { apply QltT_to_Qlt.
    apply (mixe_qlt_eq_l 0 (0 * mqd_invSN N) ((1 - r) * mqd_invSN N)).
    - ring.
    - exact (Qmult_lt_compat_r 0 (1 - r) (mqd_invSN N)
               (mqd_invSN_pos N) Hrp). }
  split; [exact (Q.min_glb_lt _ _ _ Ha Hu) | split].
  - assert (Hminle : Qle (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N))
                         (lo0 * (1 # 2)%Q))
      by exact (Q.le_min_l (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N)).
    assert (Halo : Qlt (lo0 * (1 # 2)%Q) lo0).
    { apply QltT_to_Qlt.
      apply (mixe_qlt_eq_l (lo0 * (1 # 2)%Q) ((1 # 2)%Q * lo0) lo0).
      - ring.
      - apply QltT_to_Qlt.
        apply (mixe_qlt_eq_r (1 * lo0) lo0 ((1 # 2)%Q * lo0)).
        + ring.
        + exact (Qmult_lt_compat_r (1 # 2)%Q 1 lo0 Hlo0 Hhalf). }
    exact (Qle_lt_trans _ _ _ Hminle Halo).
  - assert (Hminle : Qle (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N))
                         ((1 - r) * mqd_invSN N))
      by exact (Q.le_min_r (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N)).
    assert (Hule : Qle ((1 - r) * mqd_invSN N) (1 - r)).
    { apply QleT'_to_Qle.
      apply (mixe_qle_eq_l ((1 - r) * mqd_invSN N)
               (mqd_invSN N * (1 - r)) (1 - r)).
      - ring.
      - apply QleT'_to_Qle.
        apply (mixe_qle_eq_r (mqd_invSN N * (1 - r)) (1 * (1 - r)) (1 - r)).
        + exact (Qmult_le_compat_r (mqd_invSN N) 1 (1 - r)
                    (mqd_invSN_le1 N) (Qlt_le_weak 0 (1 - r) Hrp)).
        + ring. }
    exact (Qle_lt_trans _ _ _ (Qle_trans _ _ _ Hminle Hule) Hr1l).
Qed.

Theorem mqd_q_doeblin_bound_unbounded :
  forall (N : nat) (lo0 r : Q),
    QltT 0 lo0 -> QltT 0 r -> QltT r 1 ->
    sigT (fun lo : Q =>
      And (QltT 0 lo)
        (And (QltT lo lo0)
           (QltT r (mqd_pow (1 - lo * lo) N)))).
Proof.
  intros N lo0 r Hlo0T Hr0T Hr1T.
  assert (Hlo0 : Qlt 0 lo0) by exact (QltT_to_Qlt 0 lo0 Hlo0T).
  assert (Hr0 : Qlt 0 r) by exact (QltT_to_Qlt 0 r Hr0T).
  assert (Hr1 : Qlt r 1) by exact (QltT_to_Qlt r 1 Hr1T).
  refine (existT (fun lo : Q =>
             And (QltT 0 lo)
               (And (QltT lo lo0)
                  (QltT r (mqd_pow (1 - lo * lo) N))))
             (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N)) _).
  destruct (mqd_witness_bounds N lo0 r Hlo0 Hr0 Hr1) as [W1 [W2 W3]].
  
  assert (Hshr : Qlt (mixe_qofnat N *
                       (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N) *
                        Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N)))
                  (1 - r)).
  { apply (mqd_shrink_key N
             (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N)) r).
    - exact W1.
    - exact W3.
    - lra.
    - exact (Q.le_min_r (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N)). }
  
  assert (Hx0 : Qle 0 (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N) *
                            Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N))).
  { exact (QleT'_to_Qle _ _
             (mixe_qmult_nonneg (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N))
                (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N))
                (Qlt_le_weak 0 _ W1) (Qlt_le_weak 0 _ W1))). }
  assert (Hx1 : Qle (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N) *
                      Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N)) 1).
  { apply (Qle_trans
             (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N) *
              Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N))
             (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N)) 1).
    - apply QleT'_to_Qle.
      apply (mixe_qle_eq_r
               (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N) *
                Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N))
               (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N) * 1)
               (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N))).
      + exact (QleT'_to_Qle _ _
                 (mixe_qmult_le_l
                    (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N))
                    (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N)) 1
                    (Qlt_le_weak 0 _ W1) (Qlt_le_weak _ 1 W3))).
      + ring.
    - exact (Qlt_le_weak _ 1 W3). }
  pose proof (mqd_bernoulli_lower
                (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N) *
                 Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N)) N
                Hx0 Hx1) as HB.
  assert (HK : Qlt r (mqd_pow
                (1 - Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N) *
                        Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N)) N)).
  { apply (Qlt_le_trans r
             (1 - mixe_qofnat N *
                (Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N) *
                 Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N)))
             (mqd_pow
                (1 - Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N) *
                        Qmin (lo0 * (1 # 2)%Q) ((1 - r) * mqd_invSN N)) N)).
    - lra.
    - exact HB. }
  split; [exact (Qlt_to_QltT 0 _ W1) | split].
  - exact (Qlt_to_QltT _ lo0 W2).
  - exact (Qlt_to_QltT r _ HK).
Defined.

Print Assumptions mqd_pow.
Print Assumptions mqd_invSN.
Print Assumptions mqd_znat_le_posS.
Print Assumptions mqd_invSN_pos.
Print Assumptions mqd_invSN_le1.
Print Assumptions mqd_kQ_inv_le.
Print Assumptions mqd_bernoulli_lower.
Print Assumptions mqd_bernoulli_lowerT.
Print Assumptions mqd_bern_complement.
Print Assumptions mqd_shrink_key.
Print Assumptions mqd_witness_bounds.
Print Assumptions mqd_q_doeblin_bound_unbounded.

(* ---- counting companion of the binary search: evaluation-count upper bounds and the Q-selector instance ---- *)
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
Require Import S01_BaseRing.
From Stdlib Require Import QArith.
Require Import UpReqMixLogA.

Local Open Scope Q_scope.

Fixpoint macnt_bsearch (test : nat -> bool) (f lo hi : nat) : nat * nat :=
  match f with
  | Datatypes.O => (lo, Datatypes.O)
  | Datatypes.S f' =>
      if Nat.eqb lo hi then (lo, Datatypes.O)
      else if test (Nat.div2 (Nat.add lo hi))
        then let r := macnt_bsearch test f' lo (Nat.div2 (Nat.add lo hi)) in
             (fst r, Datatypes.S (snd r))
        else let r := macnt_bsearch test f' (Datatypes.S (Nat.div2 (Nat.add lo hi))) hi in
             (fst r, Datatypes.S (snd r))
  end.

Lemma macnt_bsearch_result : forall (test : nat -> bool) (f lo hi : nat),
  fst (macnt_bsearch test f lo hi) = mixa_bsearch test f lo hi.
Proof.
  intros test f. induction f as [| f IH]; intros lo hi.
  - reflexivity.
  - cbn [macnt_bsearch mixa_bsearch]. cbv zeta. cbn [fst snd].
    destruct (Nat.eqb lo hi); [reflexivity |].
    destruct (test (Nat.div2 (Nat.add lo hi))); cbn [fst snd];
      rewrite IH; reflexivity.
Qed.

Lemma macnt_bsearch_c_le : forall (test : nat -> bool) (f lo hi : nat),
  Nat.le (snd (macnt_bsearch test f lo hi)) f.
Proof.
  intros test f. induction f as [| f IH]; intros lo hi.
  - cbn [macnt_bsearch snd]. lia.
  - cbn [macnt_bsearch]. destruct (Nat.eqb lo hi).
    + cbn [snd]. lia.
    + destruct (test (Nat.div2 (Nat.add lo hi))).
      * cbv zeta. cbn [snd].
        specialize (IH lo (Nat.div2 (Nat.add lo hi))). lia.
      * cbv zeta. cbn [snd].
        specialize (IH (Datatypes.S (Nat.div2 (Nat.add lo hi))) hi). lia.
Qed.

Theorem macnt_win_count : forall (test : nat -> bool) (K : nat),
  Nat.le (snd (macnt_bsearch test (Datatypes.S (Nat.log2 (Datatypes.S K))) 0 K))
         (Datatypes.S (Nat.log2 (Datatypes.S K))).
Proof.
  intros test K.
  pose proof (macnt_bsearch_c_le test
               (Datatypes.S (Nat.log2 (Datatypes.S K))) 0 K).
  lia.
Qed.

Theorem macnt_k_log_of_exec : forall (k0 v b0 : Q),
  mixa_k_log_of k0 v b0 =
  fst (macnt_bsearch (mixa_test k0 v b0)
         (Datatypes.S (Nat.log2 (Datatypes.S (mixa_win v (1 - k0) b0))))
         0 (mixa_win v (1 - k0) b0)).
Proof.
  intros k0 v b0. unfold mixa_k_log_of.
  symmetry. apply macnt_bsearch_result.
Qed.

Theorem macnt_k_log_of_count : forall (k0 v b0 : Q),
  Nat.le (snd (macnt_bsearch (mixa_test k0 v b0)
                (Datatypes.S (Nat.log2 (Datatypes.S (mixa_win v (1 - k0) b0))))
                0 (mixa_win v (1 - k0) b0)))
         (Datatypes.S (Nat.log2 (Datatypes.S (mixa_win v (1 - k0) b0)))).
Proof.
  intros k0 v b0.
  apply (macnt_bsearch_c_le (mixa_test k0 v b0)
           (Datatypes.S (Nat.log2 (Datatypes.S (mixa_win v (1 - k0) b0))))
           0 (mixa_win v (1 - k0) b0)).
Qed.

Theorem macnt_sel_accounts_count : forall k0 v b0 : Q,
  Qlt 0 k0 -> Qlt k0 (1#1) -> Qlt 0 v -> Qlt 0 b0 ->
  mixa_test k0 v b0 (mixa_k_log_of k0 v b0) = true /\
  (forall j : nat, Nat.lt j (mixa_k_log_of k0 v b0) ->
     mixa_test k0 v b0 j = false) /\
  Nat.le (snd (macnt_bsearch (mixa_test k0 v b0)
                (Datatypes.S (Nat.log2 (Datatypes.S (mixa_win v (1 - k0) b0))))
                0 (mixa_win v (1 - k0) b0)))
         (Datatypes.S (Nat.log2 (Datatypes.S (mixa_win v (1 - k0) b0)))).
Proof.
  intros k0 v b0 Hk0 Hk1 Hv Hb.
  pose proof (mixa_sel_accounts k0 v b0
              (Qlt_to_QltT _ _ Hk0) (Qlt_to_QltT _ _ Hk1)
              (Qlt_to_QltT _ _ Hv) (Qlt_to_QltT _ _ Hb)) as [Ht Hmin].
  pose proof (macnt_k_log_of_count k0 v b0) as Hc.
  assert (Hmin2 : forall j : nat, Nat.lt j (mixa_k_log_of k0 v b0) ->
            mixa_test k0 v b0 j = false).
  { intros j Hj.
    exact (Hmin j (NatLe_lift (Datatypes.S j)
                     (mixa_k_log_of k0 v b0) Hj)). }
  split; [exact Ht | split; [exact Hmin2 | exact Hc]].
Qed.

Print Assumptions macnt_bsearch_result.
Print Assumptions macnt_bsearch_c_le.
Print Assumptions macnt_win_count.
Print Assumptions macnt_k_log_of_exec.
Print Assumptions macnt_k_log_of_count.
Print Assumptions macnt_sel_accounts_count.
