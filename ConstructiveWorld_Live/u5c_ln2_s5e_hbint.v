(* ===================================================================== *)
(* Module   : u5c_ln2_s5e_hbint                                          *)
(* Mission. Integrality leg of the ln 2 companion numerator: with        *)
(*   Lambda_n := lcm(1..n) the rescaled companion B'_n := s5d_bq n =     *)
(*   (Lambda_n * 2^(n+1)) * bv_p n carries an explicit integer witness   *)
(*   for every n (s5e_hbint : forall n, sigT (fun z : Z => QeqT          *)
(*   (s5d_bq n) (z#1))); absorption runs termwise over the Laurent sum   *)
(*   of bv_p; exact pins: s5d_bq 3 = 4192 and s5d_bq 4 = 85440.          *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete (QeqT), S03_QExp,      *)
(*   HansonLcm (hl_lcm_upto, hl_lcm_divide_all, hl_le_t), BeukersLists,  *)
(*   BeukersVariant (bv_p, bv_c, bv_q2), abl_ln2_reorder,                *)
(*   abl_ln2_tail_bound (lnt_pow2_pos), u5c_ln2_gap2_bridge,             *)
(*   u5c_ln2_s5d_shape, u5c_ln2_s5c_supply; Stdlib QArith, Qabs,         *)
(*   ZArith, Arith, Lia, Setoid, Qfield.                                 *)
(* References. NsepBudgetVerify.v (landing form, tail assumption audit); *)
(*   abl_ln2_numer_int.v (sibling integrality leg); s5d_shape (bq face). *)
(* Constructivity. Every statement face is Set-valued: sigT witnesses    *)
(*   over Z, Q equalities on the decidable QeqT carrier, nat order       *)
(*   premises on hl_le_t; no sigT carrier embeds a Prop component; Prop  *)
(*   occurs only as side premises (nonzero Z denominators, k <> n) and   *)
(*   inside proof bodies. Every face ends Defined (no Qed anywhere);     *)
(*   vm_compute is confined to the concrete n = 4 pin; zero axioms,      *)
(*   zero admits, zero classical logic. Source faces that cannot         *)
(*   survive the Set recast are folded into proof bodies: the pure-Prop  *)
(*   helpers; the sigT-with-Prop-eq division witnesses and the           *)
(*   negative-argument bv_q2 transfer (inline in s5e_term_nz); and       *)
(*   s5e_qeqT_zq/s5e_qeqT_mult_l yield to qeq_imp_qeqT/gap2_qeqT_mult_l. *)
(* Build. rocq c -native-compiler no -q -Q <world root> ""               *)
(*   u5c_ln2_s5e_hbint.v (Rocq 9.3), single shot, same-world .vo chain.  *)
(* ===================================================================== *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import HansonLcm.
Require Import BeukersLists.
Require Import BeukersVariant.
Require Import abl_ln2_reorder.
Require Import abl_ln2_tail_bound.
Require Import u5c_ln2_gap2_bridge.
Require Import u5c_ln2_s5d_shape.
Require Import u5c_ln2_s5c_supply.
From Stdlib Require Import QArith.QArith QArith.Qabs ZArith.ZArith
  Arith.Arith.
From Stdlib Require Import Lia Setoid Qfield.

Open Scope nat_scope.

(* Section 0. The Z-companion carrier and Q arithmetic micro lemmas. *)

Definition s5e_Zq (q : Q) : Set := sigT (fun z : Z => QeqT q ((z # 1)%Q)).

Lemma s5e_qeqT_sym : forall a b : Q, QeqT a b -> QeqT b a.
Proof.
  intros a b H. apply qeq_imp_qeqT. apply (Qeq_sym _ _). apply qeqT_imp_qeq. exact H.
Defined.

Lemma s5e_Zq_z : forall z : Z, s5e_Zq ((z # 1)%Q).
Proof. intro z. exists z. apply qeq_imp_qeqT. reflexivity. Defined.

Lemma s5e_zmul_zq : forall x y : Z, QeqT (((x # 1) * (y # 1))%Q) (((x * y)%Z) # 1)%Q.
Proof.
  intros x y. apply qeq_imp_qeqT. unfold Qeq. cbn [Qnum Qden Qmult Pos.mul]. ring.
Defined.

Lemma s5e_Zq_add : forall a b : Q, s5e_Zq a -> s5e_Zq b -> s5e_Zq (a + b)%Q.
Proof.
  intros a b [za Ea] [zb Eb]. exists (za + zb)%Z. apply qeq_imp_qeqT.
  setoid_rewrite (qeqT_imp_qeq _ _ Ea). setoid_rewrite (qeqT_imp_qeq _ _ Eb).
  unfold Qeq. cbn [Qnum Qden Qplus Qmult Pos.mul]. ring.
Defined.

Lemma s5e_Zq_mul : forall a b : Q, s5e_Zq a -> s5e_Zq b -> s5e_Zq (a * b)%Q.
Proof.
  intros a b [za Ea] [zb Eb]. exists (za * zb)%Z. apply qeq_imp_qeqT.
  setoid_rewrite (qeqT_imp_qeq _ _ Ea). setoid_rewrite (qeqT_imp_qeq _ _ Eb).
  exact (qeqT_imp_qeq _ _ (s5e_zmul_zq za zb)).
Defined.

Lemma s5e_Zq_neg : forall a : Q, s5e_Zq a -> s5e_Zq ((- a)%Q).
Proof.
  intros a [za Ea]. exists (Z.opp za). apply qeq_imp_qeqT.
  setoid_rewrite (qeqT_imp_qeq _ _ Ea).
  unfold Qeq. cbn [Qnum Qden Qopp Qmult Pos.mul]. ring.
Defined.

Lemma s5e_Zq_compat : forall q q' : Q, QeqT q q' -> s5e_Zq q -> s5e_Zq q'.
Proof.
  intros q q' H [z Ez]. exists z.
  apply (gap2_qeqT_trans q' q ((z # 1)%Q)).
  - apply (s5e_qeqT_sym q q' H).
  - exact Ez.
Defined.

Lemma s5e_qpow1 : forall m : nat, QeqT (q_pow (1 # 1)%Q m) 1%Q.
Proof.
  intros m. apply qeq_imp_qeqT. induction m as [| m IH].
  - reflexivity.
  - cbn [q_pow]. rewrite IH. ring.
Defined.

Lemma s5e_qpow2_Zexpl : forall m : nat,
  QeqT (q_pow (2 # 1)%Q m) ((Z.of_nat (2 ^ m)) # 1)%Q.
Proof.
  intros m. apply qeq_imp_qeqT. induction m as [| m IH].
  - reflexivity.
  - cbn [q_pow]. rewrite IH.
    transitivity (((Z.of_nat 2) # 1) * ((Z.of_nat (2 ^ m)) # 1))%Q.
    { reflexivity. }
    pose proof (qeqT_imp_qeq _ _ (bk_Qmul_nat 2 (2 ^ m))) as Hbm.
    rewrite Hbm. cbn [Nat.pow]. reflexivity.
Defined.

Lemma s5e_psQ1_Z : forall (N : nat) (f : nat -> Q),
  (forall k : nat, hl_le_t (Datatypes.S k) N -> s5e_Zq (f k)) ->
  s5e_Zq (bk_psQ f N 1%Q).
Proof.
  intros N f. induction N as [| m IHN]; intro H.
  - exists 0%Z. apply qeq_imp_qeqT. cbn [bk_psQ]. ring.
  - cbn [bk_psQ]. apply s5e_Zq_add.
    + apply IHN. intros k Hk. apply H. apply hl_le_to_le_t.
      apply hl_le_t_to_le in Hk. lia.
    + apply s5e_Zq_mul.
      * apply H. apply hl_le_to_le_t. apply Nat.lt_succ_diag_r.
      * apply (s5e_Zq_compat 1%Q (q_pow (1 # 1)%Q m)).
        -- apply s5e_qeqT_sym. apply s5e_qpow1.
        -- apply s5e_Zq_z.
Defined.

Lemma s5e_psQ_scal : forall (N : nat) (c : Q) (g : nat -> Q),
  QeqT (c * bk_psQ g N 1%Q)%Q (bk_psQ (fun k : nat => (c * g k)%Q) N 1%Q).
Proof.
  intros N c g. induction N as [| m IH].
  - apply qeq_imp_qeqT. cbn [bk_psQ]. ring.
  - cbn [bk_psQ]. apply qeq_imp_qeqT.
    transitivity ((c * bk_psQ g m 1%Q + c * (g m * q_pow (1 # 1)%Q m))%Q).
    { ring. }
    setoid_rewrite (qeqT_imp_qeq _ _ IH). ring.
Defined.

(* Section 1. Two-power-free coefficient integrality and the absorption algebra. *)

Lemma s5e_bvneg_Z : forall k : nat, s5e_Zq (bv_negpow k).
Proof.
  induction k as [| k IH].
  - exists 1%Z. reflexivity.
  - destruct IH as [z Ez]. exists (Z.opp z). unfold bv_negpow.
    apply qeq_imp_qeqT.
    setoid_rewrite (qeqT_imp_qeq _ _ Ez).
    unfold Qeq. cbn [Qnum Qden Qopp Qmult Pos.mul]. ring.
Defined.

Lemma s5e_bvc_Z : forall n j : nat, s5e_Zq (bv_c n j).
Proof.
  intros n j. unfold bv_c. apply s5e_Zq_mul.
  - apply s5e_bvneg_Z.
  - apply s5e_psQ1_Z. intros k Hk. cbv beta.
    destruct (andb (Nat.leb k n) (Nat.leb (j - k) n)) eqn:Ec.
    + apply s5e_Zq_mul.
      * apply s5e_Zq_z.
      * apply (s5e_Zq_compat ((Z.of_nat (2 ^ (n - (j - k)))) # 1)%Q).
        -- apply s5e_qeqT_sym. apply s5e_qpow2_Zexpl.
        -- apply s5e_Zq_z.
    + exists 0%Z. cbv iota. reflexivity.
Defined.

Lemma s5e_zq_prod3 : forall x y pw : Z,
  QeqT (((x * y * (pw - 1))%Z # 1)%Q)
       (((x # 1)%Q * ((y # 1)%Q * ((pw # 1)%Q - 1%Q)%Q))%Q).
Proof.
  intros x y pw. apply qeq_imp_qeqT. unfold Qeq.
  cbn [Qnum Qden Qplus Qminus Qopp Qmult Pos.mul]. ring.
Defined.

Lemma s5e_zq_prod4 : forall x pw zc : Z,
  QeqT (((x * zc * (1 - pw))%Z # 1)%Q)
       ((((x # 1)%Q - ((pw * x)%Z # 1)%Q)%Q * ((zc # 1)%Q))%Q).
Proof.
  intros x pw zc. apply qeq_imp_qeqT. unfold Qeq, Qminus.
  cbn [Qnum Qden Qplus Qminus Qopp Qmult Pos.mul]. ring.
Defined.

Lemma s5e_div_cancel : forall y x : Z, y <> 0%Z ->
  QeqT (((y * x)%Z # 1)%Q * Qinv ((y # 1)%Q)) ((x # 1)%Q).
Proof.
  intros y x Hy. apply qeq_imp_qeqT.
  assert (HyQ : ~ ((y # 1)%Q == 0%Q)%Q).
  { intro E0. apply Hy. unfold Qeq in E0. cbn [Qnum Qden Qmult] in E0.
    rewrite !Z.mul_1_r in E0. exact E0. }
  pose proof (Qmult_inv_r (y # 1)%Q HyQ) as Einv.
  assert (E1 : Qeq ((x # 1)%Q) (((x # 1)%Q * ((y # 1)%Q * Qinv ((y # 1)%Q)))%Q)).
  { setoid_rewrite Einv. exact (Qeq_sym _ _ (Qmult_1_r ((x # 1)%Q))). }
  assert (E2 : Qeq (((x # 1)%Q * ((y # 1)%Q * Qinv ((y # 1)%Q)))%Q)
                   ((((x # 1)%Q * ((y # 1)%Q)) * Qinv ((y # 1)%Q))%Q)) by ring.
  assert (E3 : Qeq (((x # 1)%Q * ((y # 1)%Q))%Q) (((y * x)%Z # 1)%Q)).
  { unfold Qeq. cbn [Qnum Qden Qmult Pos.mul]. ring. }
  transitivity ((((x # 1)%Q * ((y # 1)%Q)) * Qinv ((y # 1)%Q))%Q).
  { setoid_rewrite E3. reflexivity. }
  transitivity (((x # 1)%Q * ((y # 1)%Q * Qinv ((y # 1)%Q)))%Q).
  { exact (Qeq_sym _ _ E2). }
  exact (Qeq_sym _ _ E1).
Defined.

(* Positive branch (j > n): the factor (j-n) cancels inside y*x. *)
Lemma s5e_alg_pos : forall (y x pw zc : Z) (c : Q),
  y <> 0%Z -> QeqT c ((zc # 1)%Q) ->
  QeqT (((y * x)%Z # 1)%Q * (c * (((pw # 1)%Q - 1%Q) / ((y # 1)%Q))))%Q
       (((x * zc * (pw - 1))%Z # 1)%Q).
Proof.
  intros y x pw zc c Hy0 Hc. apply qeq_imp_qeqT.
  setoid_rewrite (qeqT_imp_qeq _ _ Hc).
  pose proof (qeqT_imp_qeq _ _ (s5c_qdiv_mult ((pw # 1)%Q - 1%Q)%Q ((y # 1)%Q))) as T1.
  setoid_rewrite T1.
  pose proof (qeqT_imp_qeq _ _ (s5e_div_cancel y x Hy0)) as Ec.
  transitivity ((((y * x)%Z # 1)%Q * Qinv ((y # 1)%Q) *
                 ((zc # 1)%Q * (((pw # 1)%Q - 1%Q)%Q)))%Q).
  { ring. }
  transitivity (((x # 1)%Q * ((zc # 1)%Q * (((pw # 1)%Q - 1%Q)%Q)))%Q).
  { setoid_rewrite Ec. ring. }
  exact (Qeq_sym _ _ (qeqT_imp_qeq _ _ (s5e_zq_prod3 x zc pw))).
Defined.

(* Negative branch (j < n): both denominators (j-n) and the two power
   are absorbed by pw * (y * x). *)
Lemma s5e_alg_neg : forall (y x pw zc : Z) (c : Q),
  y <> 0%Z -> pw <> 0%Z -> QeqT c ((zc # 1)%Q) ->
  QeqT (((pw * (y * x))%Z # 1)%Q
        * (c * ((((1 # 1)%Q / ((pw # 1)%Q))%Q - 1%Q)%Q / ((y # 1)%Q))))%Q
       (((x * zc * (1 - pw))%Z # 1)%Q).
Proof.
  intros y x pw zc c Hy0 Hpw0 Hc. apply qeq_imp_qeqT.
  setoid_rewrite (qeqT_imp_qeq _ _ Hc).
  pose proof (qeqT_imp_qeq _ _
    (s5c_qdiv_mult (((1 # 1)%Q / ((pw # 1)%Q))%Q - 1%Q)%Q ((y # 1)%Q))) as T1.
  setoid_rewrite T1.
  pose proof (qeqT_imp_qeq _ _ (s5c_qdiv_mult (1 # 1)%Q ((pw # 1)%Q))) as T2.
  setoid_rewrite T2.
  pose proof (qeqT_imp_qeq _ _ (s5e_div_cancel pw (y * x) Hpw0)) as Ecp.
  pose proof (qeqT_imp_qeq _ _ (s5e_div_cancel y x Hy0)) as Ecy.
  pose proof (qeqT_imp_qeq _ _ (s5e_div_cancel y (pw * x) Hy0)) as Ecy2.
  assert (Eassoc : Qeq (((pw * (y * x))%Z # 1)%Q) (((y * (pw * x))%Z # 1)%Q))
    by (unfold Qeq; cbn [Qnum Qden Qmult Pos.mul]; ring).
  transitivity (((((pw * (y * x))%Z # 1)%Q * Qinv ((pw # 1)%Q)
                   - ((pw * (y * x))%Z # 1)%Q)%Q
                 * ((zc # 1)%Q * Qinv ((y # 1)%Q)))%Q).
  { ring. }
  transitivity ((((((y * x)%Z # 1)%Q * Qinv ((y # 1)%Q)
                    - ((y * (pw * x))%Z # 1)%Q * Qinv ((y # 1)%Q))%Q)
                 * ((zc # 1)%Q))%Q).
  { setoid_rewrite Ecp. setoid_rewrite Eassoc. ring. }
  setoid_rewrite Ecy2. setoid_rewrite Ecy.
  exact (Qeq_sym _ _ (qeqT_imp_qeq _ _ (s5e_zq_prod4 x pw zc))).
Defined.

(* Section 2. bv_q2 positive-argument transfer. *)

Lemma s5e_bvq2_pos : forall d : nat,
  QeqT (bv_q2 (Z.of_nat d)) (q_pow (2 # 1)%Q d).
Proof.
  intro d. unfold bv_q2.
  replace (Z.leb 0 (Z.of_nat d)) with true
    by (symmetry; apply Z.leb_le; apply Nat2Z.is_nonneg).
  cbv iota. rewrite Nat2Z.id. apply qeq_imp_qeqT. reflexivity.
Defined.

(* Section 3. Termwise integrality over the rescaled factor. *)

Lemma s5e_term_nz : forall (n k : nat), k <> n -> hl_le_t k (2 * n) ->
  s5e_Zq (((Z.of_nat (s5d_lam n * 2 ^ Datatypes.S n)) # 1)%Q *
          (bv_c n k * ((bv_q2 (Z.of_nat k - Z.of_nat n)%Z - 1%Q) /
                       ((Z.of_nat k - Z.of_nat n)%Z # 1))%Q)).
Proof.
  intros n k Hne Hle2.
  assert (Hle2' : (k <= 2 * n)%nat) by (apply hl_le_t_to_le in Hle2; exact Hle2).
  destruct (lt_eq_lt_dec k n) as [[Hlt | Heq] | Hgt].
  - (* negative branch: k < n *)
    assert (Hm1 : (1 <= n - k)%nat) by lia.
    assert (Hmk : (n - k <= n)%nat) by lia.
    pose proof (hl_lcm_divide_all n (n - k) Hm1 Hmk) as Hd.
    set (qn := (hl_lcm_upto n / (n - k))%nat).
    assert (Hqn : (hl_lcm_upto n = qn * (n - k))%nat).
    { unfold qn. destruct Hd as [t Ht].
      assert (E : hl_lcm_upto n / (n - k) = t%nat)
        by (rewrite Ht; apply Nat.div_mul; lia).
      rewrite E, Ht. reflexivity. }
    assert (Hp0 : (2 ^ (n - k) * 2 ^ (Datatypes.S n - (n - k))
                   = 2 ^ Datatypes.S n)%nat).
    { rewrite <- Nat.pow_add_r. f_equal. lia. }
    destruct (s5e_bvc_Z n k) as [zc Hzc].
    assert (Harg : (Z.of_nat k - Z.of_nat n)%Z = Z.opp (Z.of_nat (n - k))) by lia.
    pose proof (qeqT_imp_qeq _ _ (s5e_qpow2_Zexpl (n - k))) as Hq2d.
    assert (Hy0 : Z.opp (Z.of_nat (n - k)) <> 0%Z) by lia.
    assert (Hpw0 : (Z.of_nat (2 ^ (n - k)))%Z <> 0%Z).
    { intro E. change (Z.of_nat (2 ^ (n - k)) = Z.of_nat 0)%Z in E.
      apply Nat2Z.inj in E.
      assert (H2 : (2 <> 0)%nat) by lia.
      exact (Nat.pow_nonzero 2 (n - k) H2 E). }
    assert (HZ : Z.of_nat (s5d_lam n * 2 ^ Datatypes.S n)
                 = (Z.of_nat (2 ^ (n - k)) *
                    (Z.opp (Z.of_nat (n - k)) *
                     Z.opp (Z.of_nat qn *
                            Z.of_nat (2 ^ (Datatypes.S n - (n - k))))))%Z).
    { unfold s5d_lam. rewrite Nat2Z.inj_mul. rewrite Hqn.
      rewrite Nat2Z.inj_mul. rewrite <- Hp0. rewrite Nat2Z.inj_mul. ring. }
    exists ((- (Z.of_nat qn * Z.of_nat (2 ^ (Datatypes.S n - (n - k))))) * zc *
            (1 - Z.of_nat (2 ^ (n - k))))%Z.
    apply qeq_imp_qeqT. rewrite Harg.
    assert (Hbq : bv_q2 (Z.opp (Z.of_nat (n - k)))
                  == ((1 # 1)%Q / ((Z.of_nat (2 ^ (n - k)) # 1))%Q)).
    { unfold bv_q2.
      replace (Z.leb 0 (Z.opp (Z.of_nat (n - k)))) with false
        by (symmetry; apply Z.leb_gt; lia).
      rewrite Z.opp_involutive. rewrite Nat2Z.id. cbv beta iota.
      rewrite Hq2d. reflexivity. }
    setoid_rewrite Hbq. rewrite HZ.
    apply (qeqT_imp_qeq _ _).
    apply (s5e_alg_neg (Z.opp (Z.of_nat (n - k)))
                       (Z.opp (Z.of_nat qn * Z.of_nat (2 ^ (Datatypes.S n - (n - k)))))
                       (Z.of_nat (2 ^ (n - k))) zc (bv_c n k)).
    + exact Hy0.
    + exact Hpw0.
    + exact Hzc.
  - (* j = k = n contradicts k <> n *)
    exfalso. apply Hne. exact Heq.
  - (* positive branch: n < k *)
    assert (Hm1 : (1 <= k - n)%nat) by lia.
    assert (Hmn : (k - n <= n)%nat) by lia.
    pose proof (hl_lcm_divide_all n (k - n) Hm1 Hmn) as Hd.
    set (qn := (hl_lcm_upto n / (k - n))%nat).
    assert (Hqn : (hl_lcm_upto n = qn * (k - n))%nat).
    { unfold qn. destruct Hd as [t Ht].
      assert (E : hl_lcm_upto n / (k - n) = t%nat)
        by (rewrite Ht; apply Nat.div_mul; lia).
      rewrite E, Ht. reflexivity. }
    destruct (s5e_bvc_Z n k) as [zc Hzc].
    assert (Harg : (Z.of_nat k - Z.of_nat n)%Z = Z.of_nat (k - n)) by lia.
    pose proof (s5e_bvq2_pos (k - n)) as E2.
    pose proof (s5e_qpow2_Zexpl (k - n)) as EP.
    assert (E3 : QeqT (bv_q2 (Z.of_nat (k - n))) ((Z.of_nat (2 ^ (k - n))) # 1)%Q).
    { apply (gap2_qeqT_trans _ (q_pow (2 # 1)%Q (k - n))).
      - exact E2.
      - exact EP. }
    assert (Hy0 : Z.of_nat (k - n) <> 0%Z) by lia.
    assert (Hpw0 : (Z.of_nat (2 ^ (k - n)))%Z <> 0%Z).
    { intro E. change (Z.of_nat (2 ^ (k - n)) = Z.of_nat 0)%Z in E.
      apply Nat2Z.inj in E.
      assert (H2 : (2 <> 0)%nat) by lia.
      exact (Nat.pow_nonzero 2 (k - n) H2 E). }
    assert (HZ : Z.of_nat (s5d_lam n * 2 ^ Datatypes.S n)
                 = (Z.of_nat (k - n) * Z.of_nat (qn * 2 ^ Datatypes.S n))%Z).
    { unfold s5d_lam. rewrite Nat2Z.inj_mul. rewrite Hqn.
      rewrite !Nat2Z.inj_mul. ring. }
    exists (Z.of_nat (qn * 2 ^ Datatypes.S n) * zc *
            (Z.of_nat (2 ^ (k - n)) - 1))%Z.
    apply qeq_imp_qeqT. rewrite Harg.
    setoid_rewrite (qeqT_imp_qeq _ _ E3). rewrite HZ.
    apply (qeqT_imp_qeq _ _).
    apply (s5e_alg_pos (Z.of_nat (k - n))
                       (Z.of_nat (qn * 2 ^ Datatypes.S n))
                       (Z.of_nat (2 ^ (k - n))) zc (bv_c n k)).
    + exact Hy0.
    + exact Hzc.
Defined.

(* Section 4. Main theorem: the rescaled companion carries a Z witness. *)

Theorem s5e_hbint : forall n : nat,
  sigT (fun z : Z => QeqT (s5d_bq n) ((z # 1)%Q)).
Proof.
  intro n. unfold s5d_bq, bv_p.
  set (S := ((Z.of_nat (s5d_lam n * 2 ^ Datatypes.S n)) # 1)%Q).
  set (g := fun j : nat =>
              if Nat.eqb j n then 0%Q
              else ((bv_c n j * ((bv_q2 (Z.of_nat j - Z.of_nat n)%Z - 1%Q) /
                                ((Z.of_nat j - Z.of_nat n)%Z # 1))%Q))%Q).
  assert (Hterms : forall k : nat, hl_le_t (Datatypes.S k) (Datatypes.S (2 * n)) ->
            s5e_Zq (S * g k)).
  { intros k Hk. unfold g. cbv beta.
    destruct (Nat.eqb k n) eqn:Ek.
    - cbv iota. exists 0%Z. unfold S. apply qeq_imp_qeqT. ring.
    - apply Nat.eqb_neq in Ek.
      unfold S. apply s5e_term_nz.
      + exact Ek.
      + apply hl_le_to_le_t. apply hl_le_t_to_le in Hk. lia. }
  destruct (s5e_psQ1_Z (Datatypes.S (2 * n)) (fun k : nat => (S * g k)%Q)
             Hterms) as [zs Ez].
  assert (Hscal := s5e_psQ_scal (Datatypes.S (2 * n)) S g).
  exists (Z.opp zs). apply qeq_imp_qeqT.
  transitivity ((- (S * bk_psQ g (Datatypes.S (2 * n)) 1%Q))%Q).
  { ring. }
  transitivity ((- (bk_psQ (fun k : nat => (S * g k)%Q)
                         (Datatypes.S (2 * n)) 1%Q))%Q).
  { pose proof (qeqT_imp_qeq _ _ Hscal) as HscalQ.
    rewrite <- HscalQ. ring. }
  setoid_rewrite (qeqT_imp_qeq _ _ Ez).
  unfold Qeq. cbn [Qnum Qden Qopp Qmult Pos.mul]. ring.
Defined.

(* Section 5. Exact pins at n = 3 and n = 4. *)

Theorem s5e_runalive_z3 : QeqT (s5d_bq 3) ((4192 # 1)%Q).
Proof. exact s5d_runalive_bq3. Defined.

Theorem s5e_runalive_z4 : QeqT (s5d_bq 4) ((85440 # 1)%Q).
Proof. unfold s5d_bq. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

(* Section 6. Assumption audit. *)

Separate Extraction s5d_bq.

Print Assumptions s5e_hbint.
Print Assumptions s5e_term_nz.
Print Assumptions s5e_runalive_z3.
Print Assumptions s5e_runalive_z4.
