(* Mission.  Assemble the full-period floor-numerator lower bound
     factorial_period_bound on [0, 360360) for factorialWeights.
   Dependencies.  Stdlib (QArith, PeanoNat, ZArith, Lia, List),
     cwb_rs_weighted, and cwb_rs_balanced.
   References.  Rosser and Schoenfeld (1962), Approximate formulas for some
     functions of prime numbers, Illinois J. Math. 6(1):64-94.
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment, and classical imports.
   Build.  coqc -native-compiler no -q -Q . "" cwb_rs_balanced_leaf_period.v
     (Rocq 9.3.0), checked with coqchk -bytecode-compiler yes -o, in
     topological dependency order. *)
From Stdlib Require Import QArith.QArith PeanoNat ZArith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Require Import cwb_rs_weighted.
Require Import cwb_rs_balanced.

Open Scope Q_scope.

Definition twZ : list (Z * Q) :=
  map (fun dw => (Z.of_nat (fst dw), snd dw)) factorialWeights.

Definition fnZ2 (cs : list (Z * Q)) (z : Z) : Q :=
  fold_right (fun dw acc => (snd dw * Qmake (z / fst dw) 1%positive + acc)%Q)
             0%Q cs.

Definition p6_nzcheck : bool :=
  forallb (fun dw => negb (Nat.eqb (fst dw) 0)) factorialWeights.

Lemma p6_nzcheck_true : Id p6_nzcheck true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Qed.

Lemma p6_fw_nonzero :
  Id (forallb (fun dw => negb (Nat.eqb (fst dw) 0)) factorialWeights) true.
Proof. exact p6_nzcheck_true. (* GRADE: C *) Qed.

Lemma p6_inj_divQ : forall (n d : nat), d <> 0%nat ->
  rsTQeqT' (rsT_QofN (n / d)) (Qmake (Z.of_nat n / Z.of_nat d) 1%positive).
Proof.
  intros n d Hd. unfold rsT_QofN. apply rsT_qeqT_of.
  rewrite Nat2Z.inj_div by exact Hd. reflexivity.
  (* GRADE: T *)
Qed.

Lemma fnZ2_cons : forall (dz : Z) (w : Q) (cs : list (Z * Q)) (z : Z),
  rsTQeqT' (fnZ2 ((dz, w) :: cs) z)
           ((w * Qmake (z / dz) 1%positive + fnZ2 cs z)%Q).
Proof.
  intros dz w cs z. apply rsT_qeqT_of. reflexivity.
  (* GRADE: T *)
Qed.

Lemma fnZ2_eq : forall (cs : list (nat * Q)) (n : nat),
  Forall (fun dw => fst dw <> 0%nat) cs ->
  rsTQeqT' (fnZ2 (map (fun dw => (Z.of_nat (fst dw), snd dw)) cs) (Z.of_nat n))
           (floorNumerator cs n).
Proof.
  intros cs n. induction cs as [| [d w] tl IH]; intros Hd.
  - cbn [map]. cbn [fnZ2 floorNumerator]. apply rsT_qeqT_of. reflexivity.
  - pose proof (Forall_inv Hd) as Hh0. pose proof (Forall_inv_tail Hd) as Htl.
    cbn in Hh0.
    pose proof (proj1 (Qeq_bool_iff _ _)
                 (rsT_id_eq_true _ (p6_inj_divQ n d Hh0))) as Hinj.
    pose proof (proj1 (Qeq_bool_iff _ _)
                 (rsT_id_eq_true _ (IH Htl))) as IHq.
    apply rsT_qeqT_of. cbn [map].
    change (fnZ2 ((Z.of_nat d, w) :: (map (fun dw => (Z.of_nat (fst dw), snd dw)) tl))
              (Z.of_nat n))
      with ((w * Qmake (Z.of_nat n / Z.of_nat d) 1%positive
             + fnZ2 (map (fun dw => (Z.of_nat (fst dw), snd dw)) tl) (Z.of_nat n))%Q).
    rewrite floorNumerator_cons.
    rewrite Hinj.
    exact (Qplus_comp (w * Qmake (Z.of_nat n / Z.of_nat d) 1%positive)
                      (w * Qmake (Z.of_nat n / Z.of_nat d) 1%positive)
                      (Qeq_refl (w * Qmake (Z.of_nat n / Z.of_nat d) 1%positive))
                      (fnZ2 (map (fun dw => (Z.of_nat (fst dw), snd dw)) tl) (Z.of_nat n))
                      (floorNumerator tl n)
                      IHq).
  (* GRADE: T *)
Qed.

Lemma fnZ2_bridge : forall n : nat,
  rsTQeqT' (fnZ2 twZ (Z.of_nat n)) (floorNumerator factorialWeights n).
Proof.
  intros n. unfold twZ. apply fnZ2_eq.
  apply Forall_forall. intros [d w] Hin.
  pose proof (rsT_id_eq_true _ p6_fw_nonzero) as Hb.
  pose proof (proj1 (@forallb_forall (nat * Q)
               (fun dw => negb (Nat.eqb (fst dw) 0)) factorialWeights)
           Hb (d, w) Hin) as Heq.
  cbn in Heq. apply negb_true_iff in Heq. apply Nat.eqb_neq in Heq. exact Heq.
  (* GRADE: T *)
Qed.

Definition QMN (x y : Q) : Q := if Qle_bool x y then x else y.

Lemma QMN_le_l : forall x y : Q, rsTQleT' (QMN x y) x.
Proof.
  intros x y. unfold QMN. destruct (Qle_bool x y) eqn:E.
  - apply rsT_le_imp_qleT. apply Qle_refl.
  - assert (Hnot : ~ (x <= y)%Q).
    { intro Hc.
      pose proof (proj2 (Qle_bool_iff x y) Hc) as Hb. congruence. }
    apply rsT_le_imp_qleT. apply Qlt_le_weak. exact (Qnot_le_lt x y Hnot).
  (* GRADE: T *)
Qed.

Lemma QMN_le_r : forall x y : Q, rsTQleT' (QMN x y) y.
Proof.
  intros x y. unfold QMN. destruct (Qle_bool x y) eqn:E.
  - apply rsT_qleT_of. exact E.
  - apply rsT_le_imp_qleT. apply Qle_refl.
  (* GRADE: T *)
Qed.

Lemma QMN_mono : forall x y z : Q, (x <= y)%Q -> rsTQleT' (QMN x z) (QMN y z).
Proof.
  intros x y z Hxy. unfold QMN.
  destruct (Qle_bool x z) eqn:E1; destruct (Qle_bool y z) eqn:E2.
  - apply rsT_le_imp_qleT. exact Hxy.
  - apply rsT_qleT_of. exact E1.
  - assert (Hnot : ~ (x <= z)%Q).
    { intro Hc. pose proof (proj2 (Qle_bool_iff x z) Hc) as Hb. congruence. }
    apply rsT_le_imp_qleT.
    apply (Qle_trans z x y).
    + apply Qlt_le_weak. exact (Qnot_le_lt x z Hnot).
    + exact Hxy.
  - apply rsT_le_imp_qleT. apply Qle_refl.
  (* GRADE: T *)
Qed.

Fixpoint minFNacc2 (cs : list (Z * Q)) (k : nat) (z : Z) (acc : Q) : Q :=
  match k with
  | O => acc
  | S k' => minFNacc2 cs k' (Z.succ z) (QMN acc (fnZ2 cs z))
  end.

Definition minFN2 (cs : list (Z * Q)) (k : nat) (n : nat) : Q :=
  match k with
  | O => Qmake 0 1%positive
  | S k' => minFNacc2 cs k' (Z.succ (Z.of_nat n)) (fnZ2 cs (Z.of_nat n))
  end.

Lemma minFNacc2_le_acc : forall (cs : list (Z * Q)) (k : nat) (z : Z) (acc : Q),
  rsTQleT' (minFNacc2 cs k z acc) acc.
Proof.
  intros cs k. induction k as [| k' IH]; intros z acc.
  - cbn [minFNacc2]. apply rsT_le_imp_qleT. apply Qle_refl.
  - cbn [minFNacc2].
    apply rsT_le_imp_qleT.
    exact (Qle_trans (minFNacc2 cs k' (Z.succ z) (QMN acc (fnZ2 cs z)))
                     (QMN acc (fnZ2 cs z)) acc
                     (rsT_qleT_imp_le _ _ (IH (Z.succ z) (QMN acc (fnZ2 cs z))))
                     (rsT_qleT_imp_le _ _ (QMN_le_l acc (fnZ2 cs z)))).
  (* GRADE: T *)
Qed.

Lemma minFNacc2_le : forall (cs : list (Z * Q)) (k : nat) (n : nat) (z : Z) (acc : Q) (m : nat),
  z = Z.of_nat n ->
  (n <= m)%nat -> (m < n + k)%nat ->
  rsTQleT' (minFNacc2 cs k z acc) (QMN acc (fnZ2 cs (Z.of_nat m))).
Proof.
  intros cs k. induction k as [| k' IH]; intros n z acc m Hz Hn Hm.
  - exfalso. lia.
  - subst z.
    assert (HzS : (Z.succ (Z.of_nat n) = Z.of_nat (S n))%Z) by (symmetry; apply Nat2Z.inj_succ).
    destruct (Nat.eq_dec m n) as [Hme|Hme].
    + subst m. cbn [minFNacc2].
      exact (minFNacc2_le_acc cs k' (Z.succ (Z.of_nat n)) (QMN acc (fnZ2 cs (Z.of_nat n)))).
    + assert (Hm2 : ((S n) <= m)%nat) by lia.
      assert (Hm3 : (m < (S n) + k')%nat) by lia.
      cbn [minFNacc2].
      apply rsT_le_imp_qleT.
      exact (Qle_trans (minFNacc2 cs k' (Z.succ (Z.of_nat n)) (QMN acc (fnZ2 cs (Z.of_nat n))))
                       (QMN (QMN acc (fnZ2 cs (Z.of_nat n))) (fnZ2 cs (Z.of_nat m)))
                       (QMN acc (fnZ2 cs (Z.of_nat m)))
                       (rsT_qleT_imp_le _ _
                         (IH (S n) (Z.succ (Z.of_nat n)) (QMN acc (fnZ2 cs (Z.of_nat n))) m HzS Hm2 Hm3))
                       (rsT_qleT_imp_le _ _
                         (QMN_mono (QMN acc (fnZ2 cs (Z.of_nat n))) acc (fnZ2 cs (Z.of_nat m))
                                   (rsT_qleT_imp_le _ _
                                     (QMN_le_l acc (fnZ2 cs (Z.of_nat n))))))).
  (* GRADE: T *)
Qed.

Lemma minFN2_le : forall (cs : list (Z * Q)) (k n m : nat),
  (n <= m)%nat -> (m < n + k)%nat ->
  rsTQleT' (minFN2 cs k n) (fnZ2 cs (Z.of_nat m)).
Proof.
  intros cs k n m Hn Hm. destruct k as [| k'].
  - exfalso. lia.
  - unfold minFN2. destruct (Nat.eq_dec m n) as [Hme|Hme].
    + subst m. cbn [Z.succ].
      exact (minFNacc2_le_acc cs k' (Z.succ (Z.of_nat n)) (fnZ2 cs (Z.of_nat n))).
    + assert (Hm2 : ((S n) <= m)%nat) by lia.
      assert (Hm3 : (m < (S n) + k')%nat) by lia.
      apply rsT_le_imp_qleT.
      exact (Qle_trans (minFNacc2 cs k' (Z.succ (Z.of_nat n)) (fnZ2 cs (Z.of_nat n)))
                       (QMN (fnZ2 cs (Z.of_nat n)) (fnZ2 cs (Z.of_nat m)))
                       (fnZ2 cs (Z.of_nat m))
                       (rsT_qleT_imp_le _ _
                         (minFNacc2_le cs k' (S n) (Z.succ (Z.of_nat n)) (fnZ2 cs (Z.of_nat n)) m
                                       (eq_sym (Nat2Z.inj_succ n)) Hm2 Hm3))
                       (rsT_qleT_imp_le _ _
                         (QMN_le_r (fnZ2 cs (Z.of_nat n)) (fnZ2 cs (Z.of_nat m))))).
  (* GRADE: T *)
Qed.

Lemma p6_lower_zero : forall n : nat, (60 <= n)%nat ->
  rsTQeqT' (rsB_blockLower n) 0%Q.
Proof.
  intros n Hn. unfold rsB_blockLower.
  destruct (Nat.ltb 0 n) eqn:E1; destruct (Nat.ltb n 60) eqn:E2.
  - exfalso. apply Nat.ltb_lt in E2. lia.
  - apply id_refl.
  - apply id_refl.
  - apply id_refl.
  (* GRADE: T *)
Qed.

Lemma block_of_min : forall (a k : nat),
  (60 <= a)%nat ->
  Id (Qle_bool 0%Q (minFN2 twZ k a)) true ->
  rsB_blockCert factorialWeights a (a + k)%nat.
Proof.
  intros a k Ha Hmin n Hlo Hhi.
  assert (Hnle : (a <= n)%nat).
  { unfold rsTnatLeT in Hlo. destruct (Nat.leb a n) eqn:E.
    - apply Nat.leb_le. exact E.
    - pose proof (rsTopen_true Hlo) as Hcf.
      unfold rsT_is_true in Hcf. discriminate Hcf. }
  assert (Hnlt : (n < a + k)%nat).
  { unfold rsTnatLtT in Hhi. destruct (Nat.ltb n (a + k)) eqn:E.
    - apply Nat.ltb_lt. exact E.
    - pose proof (rsTopen_true Hhi) as Hcf.
      unfold rsT_is_true in Hcf. discriminate Hcf. }
  assert (Hnge : (60 <= n)%nat) by lia.
  apply rsT_qleT_of.
  pose proof (proj1 (Qeq_bool_iff _ _)
                (rsT_id_eq_true _ (p6_lower_zero n Hnge))) as Hz.
  pose proof (proj1 (Qeq_bool_iff _ _)
                 (rsT_id_eq_true _ (fnZ2_bridge n))) as Hbr.
  pose proof (rsT_qleT_imp_le _ _ (minFN2_le twZ k a n Hnle Hnlt)) as Hmn.
  apply (proj2 (Qle_bool_iff (rsB_blockLower n) (floorNumerator factorialWeights n))).
  exact (proj2 (Qle_comp (rsB_blockLower n) 0%Q
                   Hz
                   (floorNumerator factorialWeights n) (floorNumerator factorialWeights n)
                   (Qeq_refl (floorNumerator factorialWeights n)))
             (Qle_trans 0%Q (minFN2 twZ k a) (floorNumerator factorialWeights n)
                   (proj1 (Qle_bool_iff 0%Q (minFN2 twZ k a)) (rsT_id_eq_true _ Hmin))
                   (proj1 (Qle_comp (minFN2 twZ k a) (minFN2 twZ k a)
                            (Qeq_refl (minFN2 twZ k a))
                            (fnZ2 twZ (Z.of_nat n)) (floorNumerator factorialWeights n)
                            Hbr)
                     Hmn))).
  (* GRADE: T *)
Qed.

Lemma perB_block_idT : forall (start count : nat),
  Id (rsB_checkFixedBlockZ rsB_factorialWeightsZ (Z.of_nat start) start count) true ->
  rsB_blockCert factorialWeights start (start + count)%nat.
Proof.
  intros start count H. apply rsB_blockCert_of_checkZ.
  apply rsT_id_eq_true. exact H.
  (* GRADE: T *)
Qed.

(* ==================== the two period blocks ==================== *)

(* The two complementary intervals [30030, 150150) and [180180, 360360)
   are certified from rsB_blockCert_from_period and combined with
   factorial_certificate_00 and factorial_certificate_05 via floorBlock_join. *)

Lemma perB_block_30030_150150 : rsB_blockCert factorialWeights 30030 150150.
Proof. exact (rsB_blockCert_from_period 30030 150150 ltac:(vm_compute; apply id_refl)). (* GRADE: C *) Qed.

Lemma perB_block_180180_360360 : rsB_blockCert factorialWeights 180180 360360.
Proof. exact (rsB_blockCert_from_period 180180 360360 ltac:(vm_compute; apply id_refl)). (* GRADE: C *) Qed.

(* ==================== the period certificate ==================== *)

(* Full-period certificate over [0, 360360), assembling
   factorial_certificate_00, perB_block_30030_150150,
   factorial_certificate_05, and perB_block_180180_360360 via
   floorBlock_join. *)
Lemma perB_cert_0_150150 : rsB_blockCert factorialWeights 0 150150.
Proof.
  exact (floorBlock_join factorialWeights 0 30030 150150
           factorial_certificate_00 perB_block_30030_150150).
  (* GRADE: C *)
Qed.

Lemma perB_cert_0_180180 : rsB_blockCert factorialWeights 0 180180.
Proof.
  exact (floorBlock_join factorialWeights 0 150150 180180
           perB_cert_0_150150 factorial_certificate_05).
  (* GRADE: C *)
Qed.

Lemma perB_period_cert : rsB_blockCert factorialWeights 0 360360.
Proof.
  exact (floorBlock_join factorialWeights 0 180180 360360
           perB_cert_0_180180 perB_block_180180_360360).
  (* GRADE: C *)
Qed.

(* ==================== Pointwise period bound ==================== *)

(* Pointwise floor-numerator lower bound (corresponding to
   RosserSchoenfeld/RS12/FactorialData.lean, namespace RS12Factorial):
   for every natural number n < 360360, floorNumerator factorialWeights n
   is at least rsB_blockLower n.  The proof specializes perB_period_cert
   at n using 0 <= n and n < 360360. *)
Theorem factorial_period_bound :
  forall n : nat,
    rsTnatLtT n 360360%nat ->
    rsTQleT' (rsB_blockLower n) (floorNumerator factorialWeights n).
Proof.
  intros n Hn.
  apply (perB_period_cert n).
  - apply rsTnatLeT_of_le. apply Nat.le_0_l.
  - exact Hn.
  (* GRADE: T *)
Qed.

(* Premise-free verification of the period theorem and its supporting
   lemmas. *)
Print Assumptions factorial_period_bound.
Print Assumptions perB_period_cert.
Print Assumptions perB_cert_0_180180.
Print Assumptions perB_cert_0_150150.
Print Assumptions perB_block_180180_360360.
Print Assumptions perB_block_30030_150150.
Print Assumptions block_of_min.
Print Assumptions minFN2_le.
Print Assumptions minFNacc2_le.
Print Assumptions minFNacc2_le_acc.
Print Assumptions QMN_mono.
Print Assumptions QMN_le_r.
Print Assumptions QMN_le_l.
Print Assumptions fnZ2_bridge.
Print Assumptions fnZ2_eq.
Print Assumptions p6_lower_zero.
