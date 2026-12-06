(* ============================================================================================ *)
(* Module : lw0leaf_lw13                                                                        *)
(* Mission. Explicit envelopes for the even-term sum leibsep_abssum B n and the odd-term sum    *)
(* leibsep_abssum_cos B n of the Leibniz pi series on Q: power, factorial and division helpers; *)
(* term domination by (B^4/24) * (B^2/30)^(n+1); nonnegativity; adjacent and index              *)
(* monotonicity; and the constant envelopes 1 + 121/18 + 73205/5364 for leibsep_abssum and      *)
(* (11/3) times that constant for leibsep_abssum_cos, both whenever |B| <= 11/3.                *)
(* Dependencies. lw0leaf_lw04 (leibsep_abssum, leibsep_abssum_cos); lw0leaf_lw07                *)
(* (leibsep_abs_ge_self); lw0leaf_lw12 (lw62_qdiv_le, lw62_qdiv_nonneg, lw95_mul0,              *)
(* lw95_mul_le_compat); S01_BaseRing; S02_CauchyComplete (QleT', Qle_to_QleT', QleT'_to_Qle);   *)
(* S03_QExp; S10_KVQuantTrig; PiEnvelope; UpReqIrrationalCriterion; UpReqAltSumPos;             *)
(* LW2TrigBridge; LW0MLicBridge; LW0PiIrrational; Stdlib QArith, Qabs, Qminmax, Lia, ZArith,    *)
(* Lqa.                                                                                         *)
(* References. ConstructiveWorld_Live/Local/LW0LeibSeparation.v, source lines 4122-4773; the    *)
(* geometric majorant of the even terms with ratio B^2/30 and the explicit bound 11/3 on |B|.   *)
(* Constructivity. Comparison conclusions on the Set face QleT' end Defined; the pure           *)
(* comparison lemmas on Qeq, Qle and Qlt keep their logical faces and end Qed; proofs are       *)
(* constructive, assumption-free and premise-free, no classical extensions.                     *)
(* Build. coqc -native-compiler no -q -Q <Set Live root> "" -Q <leaf dir> "" lw0leaf_lw13.v     *)
(* ============================================================================================ *)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import QArith.Qminmax.
From Stdlib Require Import Lia ZArith.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S10_KVQuantTrig.
Require Import PiEnvelope.
Require Import UpReqIrrationalCriterion.
Require Import UpReqAltSumPos.
Require Import LW2TrigBridge.
Require Import LW0MLicBridge.
Require Import LW0PiIrrational.
From Stdlib Require Import Lqa.
Require Export lw0leaf_lw04.
Require Export lw0leaf_lw07.
Require Export lw0leaf_lw12.

Lemma lw95_qpow_nonneg : forall (x : Q) (m : nat),
  Qle 0 x -> Qle 0 (q_pow x m).
Proof.
  intros x m Hx. induction m as [|m IHm].
  - change (q_pow x 0) with 1%Q. lra.
  - rewrite lw0_q_pow_S. apply lw95_mul0; assumption.
Qed.

Lemma lw95_qfact_mono : forall (d i : nat), Qle (q_fact i) (q_fact (i + d)%nat).
Proof.
  induction d as [|d IHd]; intros i.
  - rewrite <- plus_n_O. apply Qle_refl.
  - rewrite <- (plus_n_Sm i d).
    apply (Qle_trans (q_fact i) (q_fact (i + d)%nat)
                     (q_fact (Datatypes.S (i + d)))).
    + apply IHd.
    + pose proof (qeqT_imp_qeq _ _ (q_fact_succ (i + d)%nat)) as Hs.
      rewrite Hs.
      apply (Qle_trans _ (1 * q_fact (i + d)) _).
      * rewrite Qmult_1_l. apply Qle_refl.
      * apply Qmult_le_compat_r.
        -- unfold Qle. simpl. lia.
        -- apply Qlt_le_weak. apply QltT_to_Qlt. apply q_fact_pos.
Qed.

Lemma lw95_qfact_le : forall (a b : nat), (a <= b)%nat -> Qle (q_fact a) (q_fact b).
Proof.
  intros a b Hle.
  assert (Heq : (a + (b - a))%nat = b) by lia.
  rewrite <- Heq.
  apply lw95_qfact_mono.
Qed.

(* Prop-face bridge: Qeq equality yields Qle on the logical face. *)
Lemma lw13_qeq_le : forall a b : Q, (a == b)%Q -> Qle a b.
Proof.
  intros a b H. exact (QleT'_to_Qle a b (qeq_le a b (qeq_imp_qeqT a b H))).
Qed.

(* ---------- Section 1: basic positivity facts ---------- *)

Lemma lw62_q30_pos : Qlt 0 (30 # 1)%Q.
Proof. compute. reflexivity. Qed.

Lemma lw62_qinv30_pos : Qlt 0 (1 # 30)%Q.
Proof. compute. reflexivity. Qed.

(* ---------- Section 2: square and absolute-value helpers ---------- *)

(* An integer square is nonnegative, by the three-case sign analysis over Z. *)
Lemma lw62_zsquare_nonneg : forall n : Z, (0 <= n * n)%Z.
Proof.
  intros n.
  assert (Htri : (n = 0 \/ 0 < n \/ n < 0)%Z) by lia.
  destruct Htri as [H0 | Hrest].
  - rewrite H0. apply Z.le_refl.
  - destruct Hrest as [Hpos | Hneg].
    + apply Z.mul_nonneg_nonneg; apply Z.lt_le_incl; exact Hpos.
    + assert (Hnn : (0 <= - n)%Z) by lia.
      replace (n * n)%Z with ((- n) * (- n))%Z by ring.
      apply Z.mul_nonneg_nonneg; assumption.
Qed.

(* Nonnegativity of a square factor: x * x is at least zero. *)
Lemma lw62_sq_nonneg : forall x : Q, Qle 0 (x * x).
Proof.
  intros [nx dx]. unfold Qle. simpl.
  rewrite Z.mul_1_r.
  apply lw62_zsquare_nonneg.
Qed.

(* Absolute value of a power: |x^k| equals |x|^k. *)
Lemma lw62_qpow_abs : forall (B : Q) (k : nat),
  Qabs (q_pow B k) == q_pow (Qabs B) k.
Proof.
  intros B k. induction k as [|k IHk].
  - reflexivity.
  - rewrite lw0_q_pow_S, lw0_q_pow_S, Qabs_Qmult, IHk. reflexivity.
Qed.

(* ---------- Section 3: natural-number embedding and power arithmetic helpers ---------- *)

Lemma lw62_qofnat_nonneg : forall k : nat, QleT' 0 (lw0_q_of_nat k).
Proof.
  induction k as [|k IHk].
  - apply qeq_leT'. apply qeq_imp_qeqT. reflexivity.
  - apply Qle_to_QleT'.
    pose proof (QleT'_to_Qle _ _ IHk).
    rewrite lw0_q_of_nat_succ.
    lra.
Defined.

(* Additive lower bound of the embedding: lw0_q_of_nat a is at most lw0_q_of_nat (a + b). *)
Lemma lw62_qofnat_ge_add : forall (a b : nat),
  QleT' (lw0_q_of_nat a) (lw0_q_of_nat (a + b)%nat).
Proof.
  intros a b. induction b as [|b IHb].
  - rewrite Nat.add_0_r. apply qleT'_refl.
  - replace (a + Datatypes.S b)%nat with (Datatypes.S (a + b)) by lia.
    apply Qle_to_QleT'.
    rewrite lw0_q_of_nat_succ.
    pose proof (QleT'_to_Qle _ _ IHb).
    lra.
Defined.

Lemma lw62_qofnat_mono : forall (a b : nat), (a <= b)%nat ->
  QleT' (lw0_q_of_nat a) (lw0_q_of_nat b).
Proof.
  intros a b Hle.
  replace b with (a + (b - a))%nat by lia.
  exact (lw62_qofnat_ge_add a (b - a)).
Defined.

Lemma lw62_qpow_even_nonneg : forall (x : Q) (j : nat),
  QleT' 0 (q_pow x (2 * j)%nat).
Proof.
  intros x j. induction j as [|j IHj].
  - apply Qle_to_QleT'. compute. intro Hc. discriminate Hc.
  - replace (2 * Datatypes.S j)%nat
      with (Datatypes.S (Datatypes.S (2 * j))) by lia.
    apply Qle_to_QleT'.
    rewrite lw0_q_pow_S, lw0_q_pow_S.
    rewrite (Qmult_assoc x x (q_pow x (2 * j))).
    apply lw95_mul0.
    + apply lw62_sq_nonneg.
    + apply QleT'_to_Qle. exact IHj.
Defined.

Lemma lw62_qpow_add : forall (x : Q) (n m : nat),
  q_pow x (n + m)%nat == q_pow x n * q_pow x m.
Proof.
  intros x n m. induction n as [|n IHn].
  - cbn [q_pow]. rewrite Nat.add_0_l, Qmult_1_l. reflexivity.
  - replace (Datatypes.S n + m)%nat with (Datatypes.S (n + m)) by lia.
    rewrite lw0_q_pow_S, lw0_q_pow_S, IHn. ring.
Qed.


Fixpoint lw62_rsum (r : Q) (n : nat) : Q :=
  match n with
  | 0%nat => 1%Q
  | Datatypes.S m => lw62_rsum r m + q_pow r (Datatypes.S m)
  end.

Lemma lw62_rsum_tele : forall (r : Q) (n : nat),
  (lw62_rsum r n * (1 - r))%Q == (1 - q_pow r (Datatypes.S n))%Q.
Proof.
  intros r n. induction n as [|n IHn].
  - cbn [lw62_rsum q_pow]. ring.
  - simpl lw62_rsum. rewrite Qmult_plus_distr_l. rewrite IHn.
    rewrite lw0_q_pow_S, lw0_q_pow_S, lw0_q_pow_S. ring.
Qed.

Lemma lw62_rsum_nonneg : forall (r : Q) (n : nat),
  Qle 0 r -> Qle 0 (lw62_rsum r n).
Proof.
  intros r n Hr. induction n as [|n IHn].
  - cbn [lw62_rsum]. lra.
  - simpl lw62_rsum. apply (Qle_trans _ (0 + 0)%Q).
    + rewrite Qplus_0_r. apply Qle_refl.
    + apply Qplus_le_compat.
      * exact IHn.
      * apply lw95_mul0.
        -- exact Hr.
        -- apply lw95_qpow_nonneg. exact Hr.
Qed.

(* Coefficient bound, independent of B: 24 * 30^m is at most (2m+4)!. *)
Lemma lw62_georatio : forall m : nat,
  QleT' ((24 # 1) * q_pow (30 # 1) m)%Q (q_fact (2 * m + 4)%nat).
Proof.
  induction m as [|m IHm].
  - apply Qle_to_QleT'. compute. intro Hc. discriminate Hc.
  - apply Qle_to_QleT'.
    replace (2 * Datatypes.S m + 4)%nat
      with (Datatypes.S (Datatypes.S (2 * m + 4))) by lia.
    rewrite (qeqT_imp_qeq _ _ (q_fact_succ (Datatypes.S (2 * m + 4)%nat))),
            (qeqT_imp_qeq _ _ (q_fact_succ (2 * m + 4)%nat)).
    apply (Qle_trans _ ((30 # 1) * ((24 # 1) * q_pow (30 # 1) m))%Q).
    + rewrite lw0_q_pow_S. apply lw13_qeq_le. ring.
    + apply (Qle_trans _ ((30 # 1) * q_fact (2 * m + 4))%Q).
      * rewrite (Qmult_comm (30 # 1) ((24 # 1) * q_pow (30 # 1) m)),
                (Qmult_comm (30 # 1) (q_fact (2 * m + 4))).
        apply Qmult_le_compat_r.
        -- apply QleT'_to_Qle. exact IHm.
        -- apply Qlt_le_weak. apply lw62_q30_pos.
      * rewrite Qmult_assoc.
        apply (lw95_mul_le_compat (30 # 1)
                 ((Z.of_nat (Datatypes.S (Datatypes.S (2 * m + 4))) # 1)
                  * (Z.of_nat (Datatypes.S (2 * m + 4)) # 1))
                 (q_fact (2 * m + 4)) (q_fact (2 * m + 4))).
        -- apply Qlt_le_weak. apply lw62_q30_pos.
        -- apply (Qle_trans _ ((6 # 1) * (5 # 1))%Q).
           ++ compute. intro Hc. discriminate Hc.
           ++ apply (lw95_mul_le_compat (6 # 1)
                       (Z.of_nat (Datatypes.S (Datatypes.S (2 * m + 4))) # 1)
                       (5 # 1)
                       (Z.of_nat (Datatypes.S (2 * m + 4)) # 1)).
              ** unfold Qle. cbn [Qnum Qden]. lia.
              ** unfold Qle. cbn [Qnum Qden]. lia.
              ** unfold Qle. cbn [Qnum Qden]. lia.
              ** unfold Qle. cbn [Qnum Qden]. lia.
        -- apply Qlt_le_weak. apply QltT_to_Qlt. apply q_fact_pos.
        -- apply Qle_refl.
Defined.

(* Strict positivity of powers over a positive base. *)
Lemma lw65_qpow_pos : forall (x : Q) (k : nat), Qlt 0 x -> Qlt 0 (q_pow x k).
Proof.
  intros x k Hx. induction k as [|k IHk].
  - change (q_pow x 0) with 1%Q. compute. reflexivity.
  - rewrite lw0_q_pow_S. apply Qmult_lt_0_compat; assumption.
Qed.

(* A power of a product splits into the product of the powers. *)
Lemma lw65_qpow_mul : forall (u v : Q) (k : nat),
  q_pow (u * v) k == (q_pow u k * q_pow v k)%Q.
Proof.
  intros u v k. symmetry. apply lw0_q_pow_mult.
Qed.

(* Base-one collapse of powers. *)
Lemma lw65_qpow_one : forall k : nat, q_pow (1 # 1)%Q k == (1 # 1)%Q.
Proof.
  intros k. apply lw0_q_pow_one.
Qed.

(* Inverse pairing of powers: x^k * (1/x)^k = 1 for a nonzero base x. *)
Lemma lw65_qpow_inv_pair : forall (x : Q) (k : nat),
  (~ x == 0)%Q -> q_pow x k * q_pow (/ x) k == 1%Q.
Proof.
  intros x k Hx0. induction k as [|k IHk].
  - reflexivity.
  - rewrite (lw0_q_pow_S x k), (lw0_q_pow_S (/ x) k).
    rewrite <- (Qmult_assoc x (q_pow x k) (/ x * q_pow (/ x) k)).
    rewrite (Qmult_comm (q_pow x k) (/ x * q_pow (/ x) k)).
    rewrite <- (Qmult_assoc (/ x) (q_pow (/ x) k) (q_pow x k)).
    rewrite (Qmult_assoc x (/ x) (q_pow (/ x) k * q_pow x k)).
    rewrite (Qmult_inv_r x Hx0), Qmult_1_l.
    rewrite (Qmult_comm (q_pow (/ x) k) (q_pow x k)).
    exact IHk.
Qed.

(* Division by a positive denominator compares through multiplication: from a <= c * b one gets a / b <= c. *)
Lemma lw65_qdiv_le_prod : forall a b c : Q,
  Qlt 0 b -> Qle a (c * b) -> Qle (a / b) c.
Proof.
  intros a b c Hb Hle. unfold Qdiv.
  assert (Hz : (~ b == 0)%Q)
    by (intro Hc; apply (Qlt_not_eq 0 b Hb); symmetry; exact Hc).
  apply (Qle_trans _ ((c * b) * / b)%Q).
  - apply Qmult_le_compat_r.
    + exact Hle.
    + apply Qlt_le_weak. apply Qinv_lt_0_compat. exact Hb.
  - rewrite <- (Qmult_assoc c b (/ b)), (Qmult_inv_r b Hz), Qmult_1_r.
    apply Qle_refl.
Qed.

(* Term domination: B^(2n+6)/(2n+6)! is at most (B^4/24) * (B^2/30)^(n+1). *)
Lemma lw62_item_dom : forall (B : Q) (n : nat),
  Qle (q_pow B (2 * Datatypes.S (Datatypes.S (Datatypes.S n)))
       / q_fact (2 * Datatypes.S (Datatypes.S (Datatypes.S n)))%nat)%Q
      (B * B * B * B * (1 # 24)
       * q_pow (B * B * (1 # 30)) (Datatypes.S n))%Q.
Proof.
  intros B n.
  assert (Hgeo := lw62_georatio (Datatypes.S n)).
  assert (Hid : (2 * Datatypes.S n + 4)%nat
              = (2 * Datatypes.S (Datatypes.S (Datatypes.S n)))%nat) by lia.
  rewrite Hid in Hgeo.
  assert (Ha : q_pow B (2 * Datatypes.S (Datatypes.S (Datatypes.S n)))%nat
             == (B * B * B * B * q_pow B (2 * Datatypes.S n))%Q).
  { assert (H4 : q_pow B (2 * 2)%nat == (B * B * B * B)%Q).
    { replace (2 * 2)%nat with 4%nat by lia.
      cbn [q_pow]. ring. }
    replace (2 * Datatypes.S (Datatypes.S (Datatypes.S n)))%nat
      with (2 * 2 + 2 * Datatypes.S n)%nat by lia.
    rewrite lw62_qpow_add, H4. reflexivity. }
  assert (HW : q_pow B (2 * Datatypes.S n)%nat
             == (q_pow B (Datatypes.S n) * q_pow B (Datatypes.S n))%Q).
  { replace (2 * Datatypes.S n)%nat
      with (Datatypes.S n + Datatypes.S n)%nat by lia.
    apply lw62_qpow_add. }
  assert (Hpsplit : q_pow (B * B * (1 # 30))%Q (Datatypes.S n)
                 == (q_pow B (Datatypes.S n) * q_pow B (Datatypes.S n)
                     * q_pow (1 # 30)%Q (Datatypes.S n))%Q).
  { rewrite lw65_qpow_mul, (lw65_qpow_mul B B (Datatypes.S n)). reflexivity. }
  assert (Hne30 : (~ (30 # 1) == 0)%Q).
  { intro Hc. apply (Qlt_not_eq 0 (30 # 1) lw62_q30_pos). symmetry. exact Hc. }
  assert (Hp130 : q_pow (30 # 1)%Q (Datatypes.S n) * q_pow (1 # 30)%Q (Datatypes.S n)
                == 1%Q).
  { change (q_pow (1 # 30)%Q (Datatypes.S n))
      with (q_pow (/ (30 # 1))%Q (Datatypes.S n)).
    exact (lw65_qpow_inv_pair (30 # 1) (Datatypes.S n) Hne30). }
  assert (H24 : ((1 # 24) * (24 # 1))%Q == 1%Q) by reflexivity.
  assert (Hpair : ((24 # 1) * q_pow (30 # 1)%Q (Datatypes.S n)
                   * ((1 # 24) * q_pow (1 # 30)%Q (Datatypes.S n)))%Q == 1%Q).
  { rewrite <- (Qmult_assoc (24 # 1) (q_pow (30 # 1) (Datatypes.S n))
                  ((1 # 24) * q_pow (1 # 30) (Datatypes.S n))).
    rewrite (Qmult_assoc (q_pow (30 # 1) (Datatypes.S n)) (1 # 24)
                         (q_pow (1 # 30) (Datatypes.S n))).
    rewrite (Qmult_comm (q_pow (30 # 1) (Datatypes.S n)) (1 # 24)).
    rewrite <- (Qmult_assoc (1 # 24) (q_pow (30 # 1) (Datatypes.S n))
                            (q_pow (1 # 30) (Datatypes.S n))).
    rewrite (Qmult_assoc (24 # 1) (1 # 24)
                         (q_pow (30 # 1) (Datatypes.S n)
                          * q_pow (1 # 30) (Datatypes.S n))).
    rewrite H24, Hp130. apply Qmult_1_l. }
  assert (Htgt
    : (B * B * B * B * (1 # 24)
       * (q_pow B (Datatypes.S n) * q_pow B (Datatypes.S n)
          * q_pow (1 # 30) (Datatypes.S n)))
      * q_fact (2 * Datatypes.S (Datatypes.S (Datatypes.S n)))
      == (B * B * B * B)
         * ((1 # 24) * q_pow (1 # 30) (Datatypes.S n)
            * q_fact (2 * Datatypes.S (Datatypes.S (Datatypes.S n)))
            * (q_pow B (Datatypes.S n) * q_pow B (Datatypes.S n)))).
  { ring. }
  rewrite Ha, Hpsplit, HW.
  apply lw65_qdiv_le_prod.
  - apply QltT_to_Qlt. apply q_fact_pos.
  - rewrite Htgt.
    apply (lw95_mul_le_compat (B * B * B * B) (B * B * B * B)
             (q_pow B (Datatypes.S n) * q_pow B (Datatypes.S n))
             ((1 # 24) * q_pow (1 # 30) (Datatypes.S n)
              * q_fact (2 * Datatypes.S (Datatypes.S (Datatypes.S n)))
              * (q_pow B (Datatypes.S n) * q_pow B (Datatypes.S n)))).
    + apply (Qle_trans _ ((B * B) * (B * B))%Q).
      * apply lw95_mul0; [apply lw62_sq_nonneg | apply lw62_sq_nonneg].
      * apply lw13_qeq_le. ring.
    + apply Qle_refl.
    + apply lw62_sq_nonneg.
    + apply (Qle_trans _ ((1 # 1)
                * (q_pow B (Datatypes.S n) * q_pow B (Datatypes.S n)))%Q).
      * rewrite Qmult_1_l. apply Qle_refl.
      * apply Qmult_le_compat_r.
        -- apply (Qle_trans _ (((24 # 1) * q_pow (30 # 1) (Datatypes.S n))
                               * ((1 # 24) * q_pow (1 # 30) (Datatypes.S n)))%Q).
           ++ rewrite Hpair. apply Qle_refl.
           ++ rewrite (Qmult_comm ((1 # 24) * q_pow (1 # 30) (Datatypes.S n)
                                  ) (q_fact (2 * Datatypes.S (Datatypes.S (Datatypes.S n))))).
              apply Qmult_le_compat_r.
              ** exact (QleT'_to_Qle _ _ Hgeo).
              ** apply lw95_mul0.
                 --- unfold Qle. cbn [Qnum Qden]. lia.
                 --- apply lw95_qpow_nonneg. unfold Qle. cbn [Qnum Qden]. lia.
        -- apply lw62_sq_nonneg.
Qed.

(* One-step unfolding of the sum, definitional by construction. *)
Lemma lw62_abssum_S : forall (B : Q) (n : nat),
  leibsep_abssum B (Datatypes.S n)
  == leibsep_abssum B n
     + q_pow B (2 * Datatypes.S n) / q_fact (2 * Datatypes.S n)%nat.
Proof. intros B n. reflexivity. Qed.

(* Nonnegativity of the sum: every even-power term is nonnegative. *)
Lemma lw62_abssum_nonneg : forall (B : Q) (n : nat),
  Qle 0 (leibsep_abssum B n).
Proof.
  intros B n. induction n as [|n IHn].
  - compute. intro Hc. discriminate Hc.
  - rewrite (lw62_abssum_S B n).
    pose proof (QleT'_to_Qle _ _ (lw62_qdiv_nonneg
                    (q_pow B (2 * Datatypes.S n)) (q_fact (2 * Datatypes.S n))
                    (lw62_qpow_even_nonneg B (Datatypes.S n))
                    (QltT_to_Qlt _ _ (q_fact_pos (2 * Datatypes.S n))))) as Hterm.
    lra.
Qed.

(* Adjacent monotonicity: the added term is nonnegative. *)
Lemma lw62_abssum_step_mono : forall (B : Q) (k : nat),
  QleT' (leibsep_abssum B k) (leibsep_abssum B (Datatypes.S k)).
Proof.
  intros B k. apply Qle_to_QleT'.
  rewrite (lw62_abssum_S B k).
  pose proof (QleT'_to_Qle _ _ (lw62_qdiv_nonneg
                  (q_pow B (2 * Datatypes.S k)) (q_fact (2 * Datatypes.S k))
                  (lw62_qpow_even_nonneg B (Datatypes.S k))
                  (QltT_to_Qlt _ _ (q_fact_pos (2 * Datatypes.S k))))) as Hterm.
  lra.
Defined.

(* Index monotonicity: a smaller start index gives a smaller sum. *)
Lemma lw62_abssum_mono : forall (B : Q) (n m : nat),
  (n <= m)%nat -> QleT' (leibsep_abssum B n) (leibsep_abssum B m).
Proof.
  intros B n m Hle. induction m as [|m IHm].
  - assert (Hn : n = 0%nat) by lia. subst n. apply qleT'_refl.
  - destruct (Nat.eq_dec n (Datatypes.S m)) as [Heq|Hne].
    + rewrite Heq. apply qleT'_refl.
    + assert (Hnm : (n <= m)%nat) by lia.
      apply (qleT'_trans _ (leibsep_abssum B m)).
      * exact (IHm Hnm).
      * apply lw62_abssum_step_mono.
Defined.

(* Shift step: leibsep_abssum B (n+2) is at most 1 + B^2/2 + (B^4/24) times the geometric partial sum. *)
Lemma lw62_abssum_shift : forall (B : Q) (n : nat),
  QleT' (leibsep_abssum B (Datatypes.S (Datatypes.S n)))
        ((1 + B * B * (1 # 2)
          + B * B * B * B * (1 # 24)
            * lw62_rsum (B * B * (1 # 30)) n)%Q).
Proof.
  intros B n. induction n as [|n IHn].
  - assert (HL : leibsep_abssum B (Datatypes.S (Datatypes.S 0))%nat
               == (1 + B * B * (1 # 2) + B * B * B * B * (1 # 24))%Q).
    { cbn [leibsep_abssum q_pow q_fact]. unfold Qdiv. cbn. ring. }
    apply Qle_to_QleT'.
    rewrite HL.
    change (lw62_rsum (B * B * (1 # 30)) 0) with 1%Q.
    lra.
  - apply Qle_to_QleT'.
    rewrite (lw62_abssum_S B (Datatypes.S (Datatypes.S n))).
    apply (Qle_trans
             _ ((1 + B * B * (1 # 2)
                 + B * B * B * B * (1 # 24)
                   * lw62_rsum (B * B * (1 # 30)) n
                 + (B * B * B * B * (1 # 24)
                    * q_pow (B * B * (1 # 30)) (Datatypes.S n)))%Q)).
    + apply Qplus_le_compat.
      * exact (QleT'_to_Qle _ _ IHn).
      * exact (lw62_item_dom B n).
    + apply lw13_qeq_le. cbn [lw62_rsum]. ring.
Defined.

(* ---------- Section 4: constant envelope of the even-term sum ---------- *)

Lemma lw62_abssum_env : forall (B : Q) (n : nat),
  QleT' (Qabs B) ((11 # 3)%Q) ->
  QleT' (leibsep_abssum B n) ((1 + (121 # 18) + (73205 # 5364))%Q).
Proof.
  intros B n HB.
  apply (qleT'_trans _ (leibsep_abssum B (Datatypes.S (Datatypes.S n)))).
  - apply lw62_abssum_mono. lia.
  - apply (qleT'_trans _ ((1 + B * B * (1 # 2)
            + B * B * B * B * (1 # 24)
              * lw62_rsum (B * B * (1 # 30)) n)%Q)).
    + apply lw62_abssum_shift.
    + apply Qle_to_QleT'.
      assert (HB2 : Qle (B * B) ((121 # 9))%Q).
      { apply (Qle_trans _ (Qabs B * Qabs B)%Q).
        - apply lw13_qeq_le. rewrite <- Qabs_Qmult.
          symmetry. apply Qabs_pos. apply lw62_sq_nonneg.
        - apply (lw95_mul_le_compat (Qabs B) (11 # 3) (Qabs B) (11 # 3));
            [apply Qabs_nonneg | exact (QleT'_to_Qle _ _ HB)
            | apply Qabs_nonneg | exact (QleT'_to_Qle _ _ HB)]. }
      assert (HB4 : Qle (B * B * B * B) ((14641 # 81))%Q).
      { apply (Qle_trans _ ((121 # 9) * (121 # 9))%Q).
        - apply (Qle_trans _ ((B * B) * (B * B))%Q).
          + apply lw13_qeq_le. ring.
          + apply (lw95_mul_le_compat (B * B) (121 # 9) (B * B) (121 # 9));
              [apply lw62_sq_nonneg | exact HB2 | apply lw62_sq_nonneg | exact HB2].
        - apply lw13_qeq_le. ring. }
      assert (Hr149 : Qle (lw62_rsum (B * B * (1 # 30)) n) ((270 # 149))%Q).
      { assert (Hte : Qle (lw62_rsum (B * B * (1 # 30)) n
                           * (1 - B * B * (1 # 30)))%Q 1%Q).
        { rewrite (lw62_rsum_tele (B * B * (1 # 30)) n).
          assert (Hp : Qle 0 (q_pow (B * B * (1 # 30)) (Datatypes.S n))).
          { apply lw95_qpow_nonneg. apply lw95_mul0;
              [apply lw62_sq_nonneg | apply Qlt_le_weak; apply lw62_qinv30_pos]. }
          lra. }
        assert (H1m : Qle ((149 # 270)) (1 - B * B * (1 # 30))%Q).
        { assert (Hb30 : Qle (B * B * (1 # 30)) ((121 # 270))%Q).
          { apply (Qle_trans _ ((121 # 9) * (1 # 30))%Q).
            - apply (lw95_mul_le_compat (B * B) (121 # 9) (1 # 30) (1 # 30));
                [apply lw62_sq_nonneg | exact HB2
                | apply Qlt_le_weak; apply lw62_qinv30_pos | apply Qle_refl].
            - apply lw13_qeq_le. ring. }
          lra. }
        assert (Hrs : Qle (lw62_rsum (B * B * (1 # 30)) n * (149 # 270))%Q 1%Q).
        { apply (Qle_trans _ (lw62_rsum (B * B * (1 # 30)) n
                                * (1 - B * B * (1 # 30)))%Q).
          - rewrite (Qmult_comm (lw62_rsum (B * B * (1 # 30)) n) (149 # 270)),
                    (Qmult_comm (lw62_rsum (B * B * (1 # 30)) n)
                                (1 - B * B * (1 # 30))).
            apply Qmult_le_compat_r.
            + exact H1m.
            + apply lw62_rsum_nonneg. apply lw95_mul0;
                [apply lw62_sq_nonneg | apply Qlt_le_weak; apply lw62_qinv30_pos].
          - exact Hte. }
        lra. }
      assert (H2 : Qle (B * B * (1 # 2)) ((121 # 18))%Q).
      { apply (Qle_trans _ ((121 # 9) * (1 # 2))%Q).
        - apply (lw95_mul_le_compat (B * B) (121 # 9) (1 # 2) (1 # 2));
            [apply lw62_sq_nonneg | exact HB2 | apply Qlt_le_weak; compute; reflexivity
            | apply Qle_refl].
        - apply lw13_qeq_le. ring. }
      assert (H4r : Qle (B * B * B * B * (1 # 24)
                         * lw62_rsum (B * B * (1 # 30)) n) ((73205 # 5364))%Q).
      { apply (Qle_trans _ ((14641 # 81) * (1 # 24) * (270 # 149))%Q).
        - apply (lw95_mul_le_compat
                   (B * B * B * B * (1 # 24))
                   ((14641 # 81) * (1 # 24))
                   (lw62_rsum (B * B * (1 # 30)) n) (270 # 149)).
          + apply lw95_mul0.
            * apply (Qle_trans _ ((B * B) * (B * B))%Q).
              -- apply lw95_mul0; [apply lw62_sq_nonneg | apply lw62_sq_nonneg].
              -- apply lw13_qeq_le. ring.
            * apply Qlt_le_weak; compute; reflexivity.
          + apply (lw95_mul_le_compat (B * B * B * B) (14641 # 81) (1 # 24) (1 # 24)).
            * apply (Qle_trans _ ((B * B) * (B * B))%Q).
              -- apply lw62_sq_nonneg.
              -- apply lw13_qeq_le. ring.
            * exact HB4.
            * apply Qlt_le_weak; compute; reflexivity.
            * apply Qle_refl.
          + apply lw62_rsum_nonneg. apply lw95_mul0;
              [apply lw62_sq_nonneg | apply Qlt_le_weak; apply lw62_qinv30_pos].
          + exact Hr149.
        - apply lw13_qeq_le. ring. }
      apply Qplus_le_compat.
      * apply Qplus_le_compat.
        -- apply Qle_refl.
        -- exact H2.
      * exact H4r.
Defined.

(* ---------- Section 5: the odd-term cosine sum ---------- *)

(* Sign-free term domination: each odd-power term of B is at most the matching term of |B|. *)
Lemma lw62_cos_term_dom : forall (B : Q) (m : nat),
  Qle (q_pow B (Datatypes.S (2 * m)) / q_fact (Datatypes.S (2 * m))%nat)%Q
      (q_pow (Qabs B) (Datatypes.S (2 * m)) / q_fact (Datatypes.S (2 * m))%nat)%Q.
Proof.
  intros B m. unfold Qdiv.
  apply Qmult_le_compat_r.
  - apply QleT'_to_Qle.
    apply (qleT'_trans _ (Qabs (q_pow B (Datatypes.S (2 * m))))).
    + apply leibsep_abs_ge_self.
    + apply qeq_leT'. apply qeq_imp_qeqT. apply lw62_qpow_abs.
  - apply Qlt_le_weak. apply Qinv_lt_0_compat. apply QltT_to_Qlt.
    apply q_fact_pos.
Qed.

(* Sign-free domination of sums: leibsep_abssum_cos B n is at most leibsep_abssum_cos (Qabs B) n. *)
Lemma lw62_abssum_cos_dom : forall (B : Q) (n : nat),
  Qle (leibsep_abssum_cos B n) (leibsep_abssum_cos (Qabs B) n).
Proof.
  intros B n. induction n as [|n IHn].
  - simpl leibsep_abssum_cos. apply Qle_refl.
  - simpl leibsep_abssum_cos.
    apply Qplus_le_compat.
    + exact IHn.
    + apply lw62_cos_term_dom.
Qed.

(* Odd-term domination: leibsep_abssum_cos B n is at most B * leibsep_abssum *)
(*   B n for 0 <= B, with the next odd term carried along as the induction   *)
(*   invariant.                                                              *)
Lemma lw62_abssum_cos_le : forall (B : Q) (n : nat),
  Qle 0 B -> Qle (leibsep_abssum_cos B n) (B * leibsep_abssum B n)%Q.
Proof.
  intros B n HB.
  assert (Haux : forall m : nat,
    Qle (leibsep_abssum_cos B m
         + q_pow B (Datatypes.S (2 * m)) / q_fact (Datatypes.S (2 * m))%nat)%Q
        (B * leibsep_abssum B m)%Q).
  { intro m. induction m as [|m IHm].
    - apply lw13_qeq_le. cbn [leibsep_abssum_cos leibsep_abssum q_pow q_fact].
      unfold Qdiv. cbn. ring.
    - simpl leibsep_abssum_cos.
      apply (Qle_trans _ ((B * leibsep_abssum B m
                           + q_pow B (Datatypes.S (2 * Datatypes.S m))
                             / q_fact (2 * Datatypes.S m)%nat))%Q).
      + apply Qplus_le_compat.
        * exact IHm.
        * apply (lw62_qdiv_le (q_pow B (Datatypes.S (2 * Datatypes.S m)))
                              (q_fact (Datatypes.S (2 * Datatypes.S m)))
                              (q_pow B (Datatypes.S (2 * Datatypes.S m)))
                              (q_fact (2 * Datatypes.S m))).
          -- apply QltT_to_Qlt. apply q_fact_pos.
          -- apply QltT_to_Qlt. apply q_fact_pos.
          -- rewrite (Qmult_comm (q_pow B (Datatypes.S (2 * Datatypes.S m)))
                                 (q_fact (2 * Datatypes.S m))),
                     (Qmult_comm (q_pow B (Datatypes.S (2 * Datatypes.S m)))
                                 (q_fact (Datatypes.S (2 * Datatypes.S m)))).
             apply Qmult_le_compat_r.
             ++ apply lw95_qfact_le. lia.
             ++ apply lw95_qpow_nonneg. exact HB.
      + apply lw13_qeq_le. rewrite (lw62_abssum_S B m).
        rewrite lw0_q_pow_S. unfold Qdiv. ring. }
  apply (Qle_trans _ (leibsep_abssum_cos B n
                      + q_pow B (Datatypes.S (2 * n)) / q_fact (Datatypes.S (2 * n))%nat)%Q).
  - apply (Qle_trans _ (leibsep_abssum_cos B n + 0)%Q).
    + apply lw13_qeq_le. rewrite Qplus_0_r. reflexivity.
    + apply Qplus_le_compat; [apply Qle_refl |].
      apply (QleT'_to_Qle 0 (q_pow B (Datatypes.S (2 * n))
                             / q_fact (Datatypes.S (2 * n))%nat)%Q).
      apply lw62_qdiv_nonneg.
      * apply Qle_to_QleT'. apply lw95_qpow_nonneg. exact HB.
      * apply QltT_to_Qlt. apply q_fact_pos.
  - apply Haux.
Qed.

Lemma lw62_abssum_cos_env : forall (B : Q) (n : nat),
  QleT' (Qabs B) ((11 # 3)%Q) ->
  QleT' (leibsep_abssum_cos B n)
        ((11 # 3) * (1 + (121 # 18) + (73205 # 5364)))%Q.
Proof.
  intros B n HB.
  apply (qleT'_trans _ (leibsep_abssum_cos (Qabs B) n)).
  - apply Qle_to_QleT'. apply lw62_abssum_cos_dom.
  - apply Qle_to_QleT'.
    apply (Qle_trans _ (Qabs B * leibsep_abssum (Qabs B) n)%Q).
    + apply lw62_abssum_cos_le. apply Qabs_nonneg.
    + apply (lw95_mul_le_compat (Qabs B) (11 # 3)
               (leibsep_abssum (Qabs B) n)
               (1 + (121 # 18) + (73205 # 5364))).
      * apply Qabs_nonneg.
      * exact (QleT'_to_Qle _ _ HB).
      * apply lw62_abssum_nonneg.
      * assert (Henv : QleT' (leibsep_abssum (Qabs B) n)
                         (1 + (121 # 18) + (73205 # 5364))).
        { apply (lw62_abssum_env (Qabs B) n).
          apply (qleT'_trans _ (Qabs B)).
          - apply qeq_leT'. apply qeq_imp_qeqT. apply Qabs_pos, Qabs_nonneg.
          - exact HB. }
        exact (QleT'_to_Qle _ _ Henv).
Defined.


Lemma lw1131_abssum_cos_nonneg : forall (B : Q) (n : nat),
  Qle 0 B -> Qle 0 (leibsep_abssum_cos B n).
Proof.
  intros B n HB. induction n as [| n IHn].
  - simpl. apply Qle_refl.
  - simpl leibsep_abssum_cos.
    apply (Qle_trans 0 (leibsep_abssum_cos B n)
             (leibsep_abssum_cos B n
              + B * q_pow B (n + (n + 0))
                / ((Z.pos (PosDef.Pos.of_succ_nat (n + (n + 0))) # 1)
                   * q_fact (n + (n + 0))))%Q); [exact IHn |].
    apply (Qle_trans (leibsep_abssum_cos B n)
             (leibsep_abssum_cos B n + 0)%Q
             (leibsep_abssum_cos B n
              + B * q_pow B (n + (n + 0))
                / ((Z.pos (PosDef.Pos.of_succ_nat (n + (n + 0))) # 1)
                   * q_fact (n + (n + 0))))%Q).
    * rewrite Qplus_0_r. apply Qle_refl.
    * apply (Qplus_le_compat (leibsep_abssum_cos B n) (leibsep_abssum_cos B n) 0
               (B * q_pow B (n + (n + 0))
                / ((Z.pos (PosDef.Pos.of_succ_nat (n + (n + 0))) # 1)
                   * q_fact (n + (n + 0))))%Q).
      -- apply Qle_refl.
      -- apply QleT'_to_Qle.
         apply (lw62_qdiv_nonneg _ ((Z.pos (PosDef.Pos.of_succ_nat (n + (n + 0))) # 1)
                                    * q_fact (n + (n + 0)))%Q).
         { apply Qle_to_QleT'. apply Qmult_le_0_compat.
           - exact HB.
           - apply lw95_qpow_nonneg. exact HB. }
         { apply Qmult_lt_0_compat.
           - pose proof (Pos2Z.is_pos (PosDef.Pos.of_succ_nat (n + (n + 0)))) as Hpp.
             unfold Qlt. cbn [Qnum Qden]. lia.
           - apply QltT_to_Qlt. apply q_fact_pos. }
Qed.

(* ===== Export audit: the public pieces of this module ===== *)
Check lw95_qpow_nonneg.
Check lw95_qfact_mono.
Check lw95_qfact_le.
Check lw13_qeq_le.
Check lw62_q30_pos.
Check lw62_qinv30_pos.
Check lw62_zsquare_nonneg.
Check lw62_sq_nonneg.
Check lw62_qpow_abs.
Check lw62_rsum.
Check lw62_qofnat_nonneg.
Check lw62_qofnat_ge_add.
Check lw62_qofnat_mono.
Check lw62_qpow_even_nonneg.
Check lw62_qpow_add.
Check lw62_rsum_tele.
Check lw62_rsum_nonneg.
Check lw62_georatio.
Check lw65_qpow_pos.
Check lw65_qpow_mul.
Check lw65_qpow_one.
Check lw65_qpow_inv_pair.
Check lw65_qdiv_le_prod.
Check lw62_item_dom.
Check lw62_abssum_S.
Check lw62_abssum_nonneg.
Check lw62_abssum_step_mono.
Check lw62_abssum_mono.
Check lw62_abssum_shift.
Check lw62_abssum_env.
Check lw62_cos_term_dom.
Check lw62_abssum_cos_dom.
Check lw62_abssum_cos_le.
Check lw62_abssum_cos_env.
Check lw1131_abssum_cos_nonneg.

(* ===== Closure audit: every lemma above is Closed under the global context ===== *)
Print Assumptions lw95_qpow_nonneg.
Print Assumptions lw95_qfact_mono.
Print Assumptions lw95_qfact_le.
Print Assumptions lw13_qeq_le.
Print Assumptions lw62_q30_pos.
Print Assumptions lw62_qinv30_pos.
Print Assumptions lw62_zsquare_nonneg.
Print Assumptions lw62_sq_nonneg.
Print Assumptions lw62_qpow_abs.
Print Assumptions lw62_qofnat_nonneg.
Print Assumptions lw62_qofnat_ge_add.
Print Assumptions lw62_qofnat_mono.
Print Assumptions lw62_qpow_even_nonneg.
Print Assumptions lw62_qpow_add.
Print Assumptions lw62_rsum_tele.
Print Assumptions lw62_rsum_nonneg.
Print Assumptions lw62_georatio.
Print Assumptions lw65_qpow_pos.
Print Assumptions lw65_qpow_mul.
Print Assumptions lw65_qpow_one.
Print Assumptions lw65_qpow_inv_pair.
Print Assumptions lw65_qdiv_le_prod.
Print Assumptions lw62_item_dom.
Print Assumptions lw62_abssum_S.
Print Assumptions lw62_abssum_nonneg.
Print Assumptions lw62_abssum_step_mono.
Print Assumptions lw62_abssum_mono.
Print Assumptions lw62_abssum_shift.
Print Assumptions lw62_abssum_env.
Print Assumptions lw62_cos_term_dom.
Print Assumptions lw62_abssum_cos_dom.
Print Assumptions lw62_abssum_cos_le.
Print Assumptions lw62_abssum_cos_env.
Print Assumptions lw1131_abssum_cos_nonneg.
