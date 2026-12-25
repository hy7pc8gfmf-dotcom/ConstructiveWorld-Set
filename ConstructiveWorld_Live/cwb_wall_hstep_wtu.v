(* ===================================================================== *)
(* File        : cwb_wall_hstep_wtu.v                                    *)
(* Mission. pure-Z balanced factorial bound and 13-smooth master         *)
(*   multiplicative inequality for the Chebyshev psi recurrence over     *)
(*   period 360360. Certifies exact weight balance and truncation-free   *)
(*   tail sums in Z without large unary nat literals, instantiates       *)
(*   weighted_T_upper at M = x to cancel all rsTrho x factors with zero  *)
(*   Stirling error, combines with hstep_signed_mult_rec and the         *)
(*   13-smooth prime factorization of all 134 period divisors to derive  *)
(*   hstep_Z_master_mult, and scales the six primes {2, 3, 5, 7, 11, 13} *)
(*   and log2(x) into pure powers of two to export hstep_rhs_pow2.       *)
(* Statements. hstep_wtu_balance, hstep_wtuEp_eq_Em, hstep_wtu_no_rho,   *)
(*   hstep_13smooth_base, hstep_Z_master_mult, hstep_6prime_pow2,        *)
(*   hstep_x_log2_ratio, hstep_rhs_bit_num, hstep_rhs_bits,              *)
(*   hstep_rhs_pow2.                                                     *)
(* Dependencies. Stdlib List, Bool, QArith.QArith, ZArith, PeanoNat,     *)
(*   Lia, Lqa; cwb_rs_weighted (weighted_T_upper, wtuEp, wtuEm, wtuPm,   *)
(*   wtuMn, wtuG, wtuLP, wtuRP, rsTrho, rsTiq, rsTF, rsT_qpow_nat,       *)
(*   rsT_QofN, wtuLP_nonneg); cwb_wall_hstep_rec (hstep_csZ,             *)
(*   hstep_tableZZ, hstep_csZ_to_ZZ, hstep_csZ_divides, hstep_factP_nat, *)
(*   hstep_factN_nat, hstep_signed_mult_rec, of_uint transports).        *)
(* Constructivity. pure constructive logic over nat, Z, positive, Q;     *)
(*   zero Reals or classical imports; kernel-closed (Print Assumptions   *)
(*   clean) with complete kernel-checked proofs and no unchecked-cast    *)
(*   escapes; transparent Defined throughout.                            *)
(* Build. coqc 9.3.0 rc=0; header magic 436f7121 000160bc; mtime newer   *)
(*   than source.                                                        *)
(* ===================================================================== *)

From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
From Stdlib Require Import Lqa.

Require Import cwb_rs_weighted.
Require Import cwb_wall_hstep_rec.

(* Prevent unification from ever expanding large unary nat literals or
   the 134-entry signed weight table. *)
Local Opaque Nat.of_num_uint hstep_csZ rsTL_prod.

(* ==================== Section 1: pure-Z weight balance & truncation-free wtuG ==================== *)

Definition hstep_posZ (w : Z) : Z := Z.max w 0%Z.
Definition hstep_negZ (w : Z) : Z := Z.max (- w)%Z 0%Z.

Lemma hstep_wtuPos_Z : forall w : Z, Z.of_nat (wtuPos w) = hstep_posZ w.
Proof.
  intro w. unfold wtuPos, hstep_posZ. apply Z2Nat.id. lia.
Defined.

Lemma hstep_wtuNeg_Z : forall w : Z, Z.of_nat (wtuNeg w) = hstep_negZ w.
Proof.
  intro w. unfold wtuNeg, hstep_negZ. apply Z2Nat.id. lia.
Defined.

Definition hstep_sum_PmZ (tbl : list (Z * Z)) : Z :=
  fold_right (fun dw acc => (hstep_posZ (snd dw) + acc)%Z) 0%Z tbl.

Definition hstep_sum_MnZ (tbl : list (Z * Z)) : Z :=
  fold_right (fun dw acc => (hstep_negZ (snd dw) + acc)%Z) 0%Z tbl.

Definition hstep_sum_EpZ (tbl : list (Z * Z)) (Kz : Z) : Z :=
  fold_right (fun dw acc => (hstep_posZ (snd dw) * (Kz / fst dw) + acc)%Z) 0%Z tbl.

Definition hstep_sum_EmZ (tbl : list (Z * Z)) (Kz : Z) : Z :=
  fold_right (fun dw acc => (hstep_negZ (snd dw) * (Kz / fst dw) + acc)%Z) 0%Z tbl.

Lemma hstep_sum_PmZ_val : hstep_sum_PmZ hstep_tableZZ = 74281324%Z.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_sum_MnZ_val : hstep_sum_MnZ hstep_tableZZ = 94850708%Z.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_sum_EpZ_val : hstep_sum_EpZ hstep_tableZZ 360360%Z = 670436252827%Z.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_sum_EmZ_val : hstep_sum_EmZ hstep_tableZZ 360360%Z = 670436252827%Z.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_wtuE_Z : forall (c : nat * Z) (x K : nat),
  (1 <= fst c)%nat -> Nat.divide (fst c) K ->
  (Z.of_nat (wtuE c x 1 K) = Z.of_nat x * (Z.of_nat K / Z.of_nat (fst c)))%Z.
Proof.
  intros [d w] x K Hd [q Hq].
  unfold wtuE. cbn [fst] in *.
  rewrite Nat.mul_1_l.
  rewrite Nat2Z.inj_div by lia.
  rewrite Nat2Z.inj_mul.
  assert (HqZ : Z.of_nat K = (Z.of_nat q * Z.of_nat d)%Z)
    by (rewrite Hq, Nat2Z.inj_mul; reflexivity).
  assert (Hd0 : (Z.of_nat d <> 0)%Z) by lia.
  rewrite HqZ.
  rewrite Z.mul_assoc, Z.div_mul by exact Hd0.
  rewrite Z.div_mul by exact Hd0.
  reflexivity.
Defined.

Lemma hstep_wtuE_ge_K : forall (c : nat * Z) (x K : nat),
  (1 <= fst c <= K)%nat -> Nat.divide (fst c) K -> (K <= x)%nat ->
  (K <= wtuE c x 1 K)%nat.
Proof.
  intros [d w] x K [Hd1 Hdk] [q Hq] HKx.
  cbn [fst] in *.
  apply (proj2 (Nat2Z.inj_le K (wtuE (d, w) x 1 K))).
  rewrite (hstep_wtuE_Z (d, w) x K Hd1 (ex_intro _ q Hq)).
  cbn [fst].
  assert (Hq1 : (1 <= q)%nat).
  { destruct q as [| q']; [rewrite Nat.mul_0_l in Hq; lia | lia]. }
  assert (Hdiv : (Z.of_nat K / Z.of_nat d = Z.of_nat q)%Z).
  { rewrite Hq, Nat2Z.inj_mul, Z.div_mul by lia. reflexivity. }
  rewrite Hdiv.
  pose proof (proj1 (Nat2Z.inj_le K x) HKx) as HKxZ.
  pose proof (proj1 (Nat2Z.inj_le 1 q) Hq1) as Hq1Z.
  change (Z.of_nat 1) with 1%Z in Hq1Z.
  nia.
Defined.

Lemma hstep_wtuPm_fold_Z : forall cs : list (nat * Z),
  Z.of_nat (wtuPm cs) = hstep_sum_PmZ (map (fun c => (Z.of_nat (fst c), snd c)) cs).
Proof.
  intro cs. induction cs as [| [d w] rest IH].
  - reflexivity.
  - unfold wtuPm, hstep_sum_PmZ in *. cbn [map fold_right fst snd].
    rewrite Nat2Z.inj_add, hstep_wtuPos_Z, IH. reflexivity.
Defined.

Lemma hstep_wtuMn_fold_Z : forall cs : list (nat * Z),
  Z.of_nat (wtuMn cs) = hstep_sum_MnZ (map (fun c => (Z.of_nat (fst c), snd c)) cs).
Proof.
  intro cs. induction cs as [| [d w] rest IH].
  - reflexivity.
  - unfold wtuMn, hstep_sum_MnZ in *. cbn [map fold_right fst snd].
    rewrite Nat2Z.inj_add, hstep_wtuNeg_Z, IH. reflexivity.
Defined.

Lemma hstep_wtuEp_fold_Z : forall (cs : list (nat * Z)) (x K : nat),
  Forall (fun c => (1 <= fst c <= K)%nat /\ Nat.divide (fst c) K) cs ->
  (Z.of_nat (wtuEp cs x 1 K) =
   hstep_sum_EpZ (map (fun c => (Z.of_nat (fst c), snd c)) cs) (Z.of_nat K) * Z.of_nat x)%Z.
Proof.
  intros cs x K Hfa.
  induction Hfa as [| [d w] rest [Hrng Hdvd] Hrest IH].
  - cbn [wtuEp hstep_sum_EpZ map fold_right]. ring.
  - unfold wtuEp, hstep_sum_EpZ in *. cbn [map fold_right fst snd] in *.
    rewrite Nat2Z.inj_add, Nat2Z.inj_mul, hstep_wtuPos_Z.
    rewrite (hstep_wtuE_Z (d, w) x K (proj1 Hrng) Hdvd). cbn [fst].
    rewrite IH. ring.
Defined.

Lemma hstep_wtuEm_fold_Z : forall (cs : list (nat * Z)) (x K : nat),
  Forall (fun c => (1 <= fst c <= K)%nat /\ Nat.divide (fst c) K) cs ->
  (Z.of_nat (wtuEm cs x 1 K) =
   hstep_sum_EmZ (map (fun c => (Z.of_nat (fst c), snd c)) cs) (Z.of_nat K) * Z.of_nat x)%Z.
Proof.
  intros cs x K Hfa.
  induction Hfa as [| [d w] rest [Hrng Hdvd] Hrest IH].
  - cbn [wtuEm hstep_sum_EmZ map fold_right]. ring.
  - unfold wtuEm, hstep_sum_EmZ in *. cbn [map fold_right fst snd] in *.
    rewrite Nat2Z.inj_add, Nat2Z.inj_mul, hstep_wtuNeg_Z.
    rewrite (hstep_wtuE_Z (d, w) x K (proj1 Hrng) Hdvd). cbn [fst].
    rewrite IH. ring.
Defined.

Lemma hstep_wtuG_fold_Z : forall (cs : list (nat * Z)) (x K : nat),
  Forall (fun c => (1 <= fst c <= K)%nat /\ Nat.divide (fst c) K) cs ->
  (K <= x)%nat ->
  (Z.of_nat (wtuG cs x 1 K) =
   hstep_sum_EmZ (map (fun c => (Z.of_nat (fst c), snd c)) cs) (Z.of_nat K) * Z.of_nat x
   - Z.of_nat K * hstep_sum_MnZ (map (fun c => (Z.of_nat (fst c), snd c)) cs))%Z.
Proof.
  intros cs x K Hfa HKx.
  induction Hfa as [| [d w] rest [Hrng Hdvd] Hrest IH].
  - cbn [wtuG hstep_sum_EmZ hstep_sum_MnZ map fold_right]. ring.
  - unfold wtuG, hstep_sum_EmZ, hstep_sum_MnZ in *. cbn [map fold_right fst snd] in *.
    rewrite Nat2Z.inj_add, Nat2Z.inj_mul, hstep_wtuNeg_Z.
    rewrite Nat2Z.inj_sub by (apply hstep_wtuE_ge_K; [exact Hrng | exact Hdvd | exact HKx]).
    rewrite (hstep_wtuE_Z (d, w) x K (proj1 Hrng) Hdvd). cbn [fst].
    rewrite IH. ring.
Defined.

Local Opaque wtuE wtuPm wtuMn wtuEp wtuEm wtuG.

Lemma hstep_wtu_balance : forall x : nat,
  (Z.of_nat (wtuEp hstep_csZ x 1 360360) = 670436252827 * Z.of_nat x)%Z /\
  (Z.of_nat (wtuEm hstep_csZ x 1 360360) = 670436252827 * Z.of_nat x)%Z /\
  (Z.of_nat (wtuPm hstep_csZ) = 74281324)%Z /\
  (Z.of_nat (wtuMn hstep_csZ) = 94850708)%Z /\
  ((360360 <= x)%nat ->
    Z.of_nat (wtuG hstep_csZ x 1 360360) =
    (670436252827 * Z.of_nat x - 360360 * 94850708)%Z).
Proof.
  intro x.
  split; [| split; [| split; [| split]]].
  - etransitivity; [apply (hstep_wtuEp_fold_Z hstep_csZ x 360360 hstep_csZ_divides) |].
    apply (f_equal (fun a => (a * Z.of_nat x)%Z)).
    rewrite hstep_csZ_to_ZZ, hstep_Z_of_nat_360360. exact hstep_sum_EpZ_val.
  - etransitivity; [apply (hstep_wtuEm_fold_Z hstep_csZ x 360360 hstep_csZ_divides) |].
    apply (f_equal (fun a => (a * Z.of_nat x)%Z)).
    rewrite hstep_csZ_to_ZZ, hstep_Z_of_nat_360360. exact hstep_sum_EmZ_val.
  - etransitivity; [apply hstep_wtuPm_fold_Z |].
    rewrite hstep_csZ_to_ZZ. exact hstep_sum_PmZ_val.
  - etransitivity; [apply hstep_wtuMn_fold_Z |].
    rewrite hstep_csZ_to_ZZ. exact hstep_sum_MnZ_val.
  - intro Hx360.
    etransitivity; [apply (hstep_wtuG_fold_Z hstep_csZ x 360360 hstep_csZ_divides Hx360) |].
    apply (f_equal2 Z.sub).
    + apply (f_equal (fun a => (a * Z.of_nat x)%Z)).
      rewrite hstep_csZ_to_ZZ, hstep_Z_of_nat_360360. exact hstep_sum_EmZ_val.
    + apply (f_equal2 Z.mul); [exact hstep_Z_of_nat_360360 |].
      rewrite hstep_csZ_to_ZZ. exact hstep_sum_MnZ_val.
Defined.

Lemma hstep_wtuEp_eq_Em : forall x : nat,
  wtuEp hstep_csZ x 1 360360 = wtuEm hstep_csZ x 1 360360.
Proof.
  intro x.
  destruct (hstep_wtu_balance x) as [HEp [HEm _]].
  apply Nat2Z.inj.
  exact (eq_trans HEp (eq_sym HEm)).
Defined.

(* ==================== Section 2: generic weighted_T_upper cancellation ==================== *)

Lemma hstep_qpow_ge1 : forall (q : Q) (k : nat),
  (1 <= q)%Q -> (1 <= rsT_qpow_nat q k)%Q.
Proof.
  intros q k Hq. induction k as [| k IH].
  - cbn [rsT_qpow_nat]. lra.
  - cbn [rsT_qpow_nat].
    apply (Qle_trans _ (1 * rsT_qpow_nat q k)%Q); [lra |].
    apply Qmult_le_compat_r; lra.
Defined.

Lemma hstep_qpow_mono_exp : forall (q : Q) (a b : nat),
  (1 <= q)%Q -> (a <= b)%nat -> (rsT_qpow_nat q a <= rsT_qpow_nat q b)%Q.
Proof.
  intros q a b Hq Hab.
  replace b with (a + (b - a))%nat by lia.
  rewrite (proj1 (Qeq_bool_iff _ _) (rsT_id_eq_true _ (rsTpw_add q a (b - a)))).
  pose proof (hstep_qpow_ge1 q (b - a) Hq) as Hge1.
  pose proof (rsT_qleT_imp_le _ _ (rsT_qpow_nat_pos q a ltac:(lra))) as Ha0.
  apply (Qle_trans _ (1 * rsT_qpow_nat q a)%Q); [lra |].
  rewrite (Qmult_comm (rsT_qpow_nat q a) (rsT_qpow_nat q (b - a))).
  apply Qmult_le_compat_r; assumption.
Defined.

Lemma hstep_wtu_no_rho_gen : forall (cs : list (nat * Z)) (x K : nat),
  (1 <= x)%nat -> (1 <= K)%nat ->
  (forall c : nat * Z, In c cs ->
     prod (rsTnatLeT 1 (fst c))
       (prod (rsTnatLeT (1 * fst c) x) (rsTnatDvdT (1 * fst c) (x * K)))) ->
  wtuEp cs x 1 K = wtuEm cs x 1 K ->
  ((x + 1) * wtuG cs x 1 K <= x * (wtuEp cs x 1 K - K * wtuPm cs))%nat ->
  (wtuLP cs x 1 K
   <= wtuRP cs x 1 K * rsT_qpow_nat (rsTiq x 1) (K * (wtuPm cs + wtuMn cs)))%Q.
Proof.
  intros cs x K Hx1 HK1 Hentry Hbal Hexp.
  pose proof (rsT_qleT_imp_le _ _
                (weighted_T_upper x cs x 1 K
                   (rsTnatLeT_of_le _ _ Hx1)
                   (rsTnatLeT_of_le 1 1 ltac:(clear; lia))
                   (rsTnatLeT_of_le _ _ Hx1)
                   (rsTnatLeT_of_le _ _ HK1)
                   Hentry
                   (rsTnatEqT_of_eq _ _ Hbal))) as Hraw.
  pose proof (rsT_qleT_imp_le _ _ (rsT_base_M x Hx1)) as Hrho1.
  change (1 + rsTiq 1 x)%Q with (rsTrho x) in Hrho1.
  pose proof (hstep_qpow_mono_exp (rsTrho x) _ _ Hrho1 Hexp) as Hrhole.
  assert (Hrho0 : (0 < rsTrho x)%Q) by (clear - Hrho1; lra).
  pose proof (rsT_qltT_imp_lt _ _
                (rsTpw_pos (rsTrho x) ((x + 1) * wtuG cs x 1 K) Hrho0)) as Hrhopos.
  pose proof (rsT_qleT_imp_le _ _ (wtuLP_nonneg cs x 1 K)) as HLP0.
  apply (proj1 (Qmult_le_r _ _ (rsT_qpow_nat (rsTrho x) ((x + 1) * wtuG cs x 1 K)) Hrhopos)).
  apply (Qle_trans _
           (wtuLP cs x 1 K
            * rsT_qpow_nat (rsTrho x) (x * (wtuEp cs x 1 K - K * wtuPm cs)))%Q).
  - rewrite (Qmult_comm (wtuLP cs x 1 K)
               (rsT_qpow_nat (rsTrho x) ((x + 1) * wtuG cs x 1 K))).
    rewrite (Qmult_comm (wtuLP cs x 1 K)
               (rsT_qpow_nat (rsTrho x) (x * (wtuEp cs x 1 K - K * wtuPm cs)))).
    apply Qmult_le_compat_r; assumption.
  - exact Hraw.
Defined.

Lemma hstep_exp_cmp_Z : forall xz ep pm g : Z,
  (500000 <= xz)%Z ->
  (ep = 670436252827 * xz)%Z ->
  (pm = 74281324)%Z ->
  (g = 670436252827 * xz - 360360 * 94850708)%Z ->
  (360360 * pm <= ep)%Z /\ ((xz + 1) * g <= xz * (ep - 360360 * pm))%Z.
Proof.
  intros xz ep pm g Hx Hep Hpm Hg. subst ep pm g.
  split; [lia |].
  assert (Hdiff :
    (xz * (670436252827 * xz - 360360 * 74281324)
     - (xz + 1) * (670436252827 * xz - 360360 * 94850708)
     = 6741946965413 * xz + 34180401134880)%Z) by ring.
  lia.
Defined.

(* ==================== Section 3: Q-to-Z bridge, 13-smooth identity & master inequality ==================== *)

Definition hstep_QofZ (z : Z) : Q := Qmake z 1%positive.

Lemma hstep_QofZ_eq_of_eq : forall a b : Z, a = b -> (hstep_QofZ a == hstep_QofZ b)%Q.
Proof. intros a b H. rewrite H. reflexivity. Defined.

Lemma hstep_QofZ_mul : forall a b : Z,
  (hstep_QofZ (a * b)%Z == hstep_QofZ a * hstep_QofZ b)%Q.
Proof.
  intros a b. unfold hstep_QofZ, Qeq, Qmult. cbn [Qnum Qden Pos.mul]. lia.
Defined.

Lemma hstep_QofZ_pow_nat : forall (a : Z) (k : nat),
  (hstep_QofZ (Z.pow a (Z.of_nat k)) == rsT_qpow_nat (hstep_QofZ a) k)%Q.
Proof.
  intros a k. induction k as [| k IH].
  - reflexivity.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    cbn [rsT_qpow_nat].
    rewrite hstep_QofZ_mul, IH. reflexivity.
Defined.

Lemma hstep_QofZ_le_iff : forall a b : Z,
  (hstep_QofZ a <= hstep_QofZ b)%Q <-> (a <= b)%Z.
Proof.
  intros a b. unfold hstep_QofZ, Qle. cbn [Qnum Qden]. lia.
Defined.

Lemma hstep_rsTiq_1 : forall x : nat,
  (rsTiq x 1 == hstep_QofZ (Z.of_nat x))%Q.
Proof.
  intro x. unfold rsTiq, rsT_QofN, hstep_QofZ.
  change (Z.of_nat 1) with 1%Z.
  unfold Qdiv, Qinv, Qmult, Qeq.
  cbn [Qnum Qden Pos.mul]. lia.
Defined.

Definition hstep_baseP_Z (cs : list (nat * Z)) (x K : nat) : Z :=
  fold_right (fun c acc =>
    (Z.pow (Z.of_nat (fst c)) (Z.of_nat (wtuPos (snd c) * wtuE c x 1 K)) * acc)%Z) 1%Z cs.

Definition hstep_baseN_Z (cs : list (nat * Z)) (x K : nat) : Z :=
  fold_right (fun c acc =>
    (Z.pow (Z.of_nat (fst c)) (Z.of_nat (wtuNeg (snd c) * wtuE c x 1 K)) * acc)%Z) 1%Z cs.

Lemma hstep_wtuLP_QofZ : forall (cs : list (nat * Z)) (x K : nat),
  (wtuLP cs x 1 K ==
   hstep_QofZ (Z.pow (Z.of_nat (hstep_factP_nat cs x)) (Z.of_nat K)
               * hstep_baseP_Z cs x K)%Z)%Q.
Proof.
  intros cs x K. induction cs as [| [d w] rest IH].
  - unfold wtuLP, hstep_factP_nat, hstep_baseP_Z. cbn [fold_right].
    change (Z.of_nat 1) with 1%Z.
    rewrite Z.pow_1_l by lia. rewrite Z.mul_1_r. reflexivity.
  - unfold wtuLP, hstep_factP_nat, hstep_baseP_Z in *. cbn [fold_right fst snd].
    rewrite IH.
    assert (Hf1 : (rsT_qpow_nat (rsTFq (d, w) x 1) (wtuPos w * K)
                   == hstep_QofZ (Z.pow (Z.of_nat (Nat.pow (T (x / d)) (wtuPos w))) (Z.of_nat K)))%Q).
    { unfold rsTFq, rsTF, wtuN. cbn [fst]. rewrite Nat.mul_1_l.
      change (rsT_QofN (rsTexp (x / d))) with (hstep_QofZ (Z.of_nat (T (x / d)))).
      rewrite <- hstep_QofZ_pow_nat.
      rewrite Nat2Z.inj_mul, Z.pow_mul_r by lia.
      rewrite <- Nat2Z.inj_pow. reflexivity. }
    assert (Hf2 : (rsT_qpow_nat (rsT_QofN d) (wtuPos w * wtuE (d, w) x 1 K)
                   == hstep_QofZ (Z.pow (Z.of_nat d) (Z.of_nat (wtuPos w * wtuE (d, w) x 1 K))))%Q).
    { change (rsT_QofN d) with (hstep_QofZ (Z.of_nat d)).
      rewrite <- hstep_QofZ_pow_nat. reflexivity. }
    rewrite Hf1, Hf2, <- !hstep_QofZ_mul.
    apply hstep_QofZ_eq_of_eq.
    rewrite (Nat2Z.inj_mul (Nat.pow (T (x / d)) (wtuPos w))), Z.pow_mul_l. ring.
Defined.

Lemma hstep_wtuRP_QofZ : forall (cs : list (nat * Z)) (x K : nat),
  (wtuRP cs x 1 K ==
   hstep_QofZ (Z.pow (Z.of_nat (hstep_factN_nat cs x)) (Z.of_nat K)
               * hstep_baseN_Z cs x K)%Z)%Q.
Proof.
  intros cs x K. induction cs as [| [d w] rest IH].
  - unfold wtuRP, hstep_factN_nat, hstep_baseN_Z. cbn [fold_right].
    change (Z.of_nat 1) with 1%Z.
    rewrite Z.pow_1_l by lia. rewrite Z.mul_1_r. reflexivity.
  - unfold wtuRP, hstep_factN_nat, hstep_baseN_Z in *. cbn [fold_right fst snd].
    rewrite IH.
    assert (Hf1 : (rsT_qpow_nat (rsTFq (d, w) x 1) (wtuNeg w * K)
                   == hstep_QofZ (Z.pow (Z.of_nat (Nat.pow (T (x / d)) (wtuNeg w))) (Z.of_nat K)))%Q).
    { unfold rsTFq, rsTF, wtuN. cbn [fst]. rewrite Nat.mul_1_l.
      change (rsT_QofN (rsTexp (x / d))) with (hstep_QofZ (Z.of_nat (T (x / d)))).
      rewrite <- hstep_QofZ_pow_nat.
      rewrite Nat2Z.inj_mul, Z.pow_mul_r by lia.
      rewrite <- Nat2Z.inj_pow. reflexivity. }
    assert (Hf2 : (rsT_qpow_nat (rsT_QofN d) (wtuNeg w * wtuE (d, w) x 1 K)
                   == hstep_QofZ (Z.pow (Z.of_nat d) (Z.of_nat (wtuNeg w * wtuE (d, w) x 1 K))))%Q).
    { change (rsT_QofN d) with (hstep_QofZ (Z.of_nat d)).
      rewrite <- hstep_QofZ_pow_nat. reflexivity. }
    rewrite Hf1, Hf2, <- !hstep_QofZ_mul.
    apply hstep_QofZ_eq_of_eq.
    rewrite (Nat2Z.inj_mul (Nat.pow (T (x / d)) (wtuNeg w))), Z.pow_mul_l. ring.
Defined.

Definition hstep_baseP_ZZ (tbl : list (Z * Z)) (xz Kz : Z) : Z :=
  fold_right (fun dw acc =>
    (Z.pow (fst dw) (hstep_posZ (snd dw) * (Kz / fst dw) * xz) * acc)%Z) 1%Z tbl.

Definition hstep_baseN_ZZ (tbl : list (Z * Z)) (xz Kz : Z) : Z :=
  fold_right (fun dw acc =>
    (Z.pow (fst dw) (hstep_negZ (snd dw) * (Kz / fst dw) * xz) * acc)%Z) 1%Z tbl.

Lemma hstep_baseP_Z_eq_ZZ : forall (cs : list (nat * Z)) (x K : nat),
  Forall (fun c => (1 <= fst c <= K)%nat /\ Nat.divide (fst c) K) cs ->
  hstep_baseP_Z cs x K =
  hstep_baseP_ZZ (map (fun c => (Z.of_nat (fst c), snd c)) cs) (Z.of_nat x) (Z.of_nat K).
Proof.
  intros cs x K Hfa.
  induction Hfa as [| [d w] rest [Hrng Hdvd] Hrest IH].
  - reflexivity.
  - unfold hstep_baseP_Z, hstep_baseP_ZZ in *. cbn [map fold_right fst snd] in *.
    rewrite Nat2Z.inj_mul, hstep_wtuPos_Z, (hstep_wtuE_Z (d, w) x K (proj1 Hrng) Hdvd).
    cbn [fst]. rewrite IH.
    f_equal. f_equal. ring.
Defined.

Lemma hstep_baseN_Z_eq_ZZ : forall (cs : list (nat * Z)) (x K : nat),
  Forall (fun c => (1 <= fst c <= K)%nat /\ Nat.divide (fst c) K) cs ->
  hstep_baseN_Z cs x K =
  hstep_baseN_ZZ (map (fun c => (Z.of_nat (fst c), snd c)) cs) (Z.of_nat x) (Z.of_nat K).
Proof.
  intros cs x K Hfa.
  induction Hfa as [| [d w] rest [Hrng Hdvd] Hrest IH].
  - reflexivity.
  - unfold hstep_baseN_Z, hstep_baseN_ZZ in *. cbn [map fold_right fst snd] in *.
    rewrite Nat2Z.inj_mul, hstep_wtuNeg_Z, (hstep_wtuE_Z (d, w) x K (proj1 Hrng) Hdvd).
    cbn [fst]. rewrite IH.
    f_equal. f_equal. ring.
Defined.

Lemma hstep_wtu_no_rho_to_Z_gen : forall (cs : list (nat * Z)) (x K : nat),
  (wtuLP cs x 1 K
   <= wtuRP cs x 1 K * rsT_qpow_nat (rsTiq x 1) (K * (wtuPm cs + wtuMn cs)))%Q ->
  (Z.pow (Z.of_nat (hstep_factP_nat cs x)) (Z.of_nat K) * hstep_baseP_Z cs x K
   <= Z.pow (Z.of_nat (hstep_factN_nat cs x)) (Z.of_nat K) * hstep_baseN_Z cs x K
      * Z.pow (Z.of_nat x) (Z.of_nat (K * (wtuPm cs + wtuMn cs))))%Z.
Proof.
  intros cs x K Hno.
  rewrite (hstep_wtuLP_QofZ cs x K) in Hno.
  rewrite (hstep_wtuRP_QofZ cs x K) in Hno.
  rewrite (proj1 (Qeq_bool_iff _ _)
             (rsT_id_eq_true _
                (rsTpw_compat (rsTiq x 1) (hstep_QofZ (Z.of_nat x))
                              (K * (wtuPm cs + wtuMn cs))
                              (hstep_rsTiq_1 x)))) in Hno.
  rewrite <- hstep_QofZ_pow_nat in Hno.
  rewrite <- hstep_QofZ_mul in Hno.
  exact (proj1 (hstep_QofZ_le_iff _ _) Hno).
Defined.

Lemma hstep_factN_nat_pos : forall (cs : list (nat * Z)) (x : nat),
  (1 <= hstep_factN_nat cs x)%nat.
Proof.
  intros cs x.
  induction cs as [| [d w] rest IH].
  - cbn [hstep_factN_nat fold_right]. lia.
  - unfold hstep_factN_nat in *. cbn [fold_right fst snd].
    assert (HT : (1 <= T (x / d))%nat)
      by (unfold T; exact (rsTnatLeT_imp_le _ _ (rsTexp_pos (x / d)))).
    assert (Hp : (1 <= Nat.pow (T (x / d)) (wtuNeg w))%nat).
    { induction (wtuNeg w) as [| k IHk]; [cbn [Nat.pow]; lia | cbn [Nat.pow]; nia]. }
    nia.
Defined.

Local Opaque wtuLP wtuRP rsT_qpow_nat hstep_factP_nat hstep_factN_nat hstep_baseP_Z hstep_baseN_Z.

(* ---- symbolic 13-smooth exponent algebra ---- *)

Record hstep_exp6 : Set := mk_exp6 {
  e6_2 : Z; e6_3 : Z; e6_5 : Z; e6_7 : Z; e6_11 : Z; e6_13 : Z
}.

Definition hstep_pow6 (e : hstep_exp6) : Z :=
  (Z.pow 2 (e6_2 e) * Z.pow 3 (e6_3 e) * Z.pow 5 (e6_5 e)
   * Z.pow 7 (e6_7 e) * Z.pow 11 (e6_11 e) * Z.pow 13 (e6_13 e))%Z.

Definition hstep_exp6_nonneg (e : hstep_exp6) :=
  (0 <= e6_2 e /\ 0 <= e6_3 e /\ 0 <= e6_5 e /\
   0 <= e6_7 e /\ 0 <= e6_11 e /\ 0 <= e6_13 e)%Z.

Definition hstep_exp6_zero : hstep_exp6 := mk_exp6 0%Z 0%Z 0%Z 0%Z 0%Z 0%Z.

Definition hstep_exp6_add (a b : hstep_exp6) : hstep_exp6 :=
  mk_exp6 (e6_2 a + e6_2 b)%Z (e6_3 a + e6_3 b)%Z (e6_5 a + e6_5 b)%Z
          (e6_7 a + e6_7 b)%Z (e6_11 a + e6_11 b)%Z (e6_13 a + e6_13 b)%Z.

Definition hstep_exp6_scale (k : Z) (a : hstep_exp6) : hstep_exp6 :=
  mk_exp6 (k * e6_2 a)%Z (k * e6_3 a)%Z (k * e6_5 a)%Z
          (k * e6_7 a)%Z (k * e6_11 a)%Z (k * e6_13 a)%Z.

Lemma hstep_exp6_add_nonneg : forall a b : hstep_exp6,
  hstep_exp6_nonneg a -> hstep_exp6_nonneg b ->
  hstep_exp6_nonneg (hstep_exp6_add a b).
Proof.
  intros [a2 a3 a5 a7 a11 a13] [b2 b3 b5 b7 b11 b13] Ha Hb.
  unfold hstep_exp6_nonneg, hstep_exp6_add in *. cbn in *. lia.
Defined.

Lemma hstep_exp6_scale_nonneg : forall (k : Z) (a : hstep_exp6),
  (0 <= k)%Z -> hstep_exp6_nonneg a ->
  hstep_exp6_nonneg (hstep_exp6_scale k a).
Proof.
  intros k [a2 a3 a5 a7 a11 a13] Hk Ha.
  unfold hstep_exp6_nonneg, hstep_exp6_scale in *. cbn in *. nia.
Defined.

Lemma hstep_exp6_scale_add : forall (k : Z) (a b : hstep_exp6),
  hstep_exp6_scale k (hstep_exp6_add a b) =
  hstep_exp6_add (hstep_exp6_scale k a) (hstep_exp6_scale k b).
Proof.
  intros k [a2 a3 a5 a7 a11 a13] [b2 b3 b5 b7 b11 b13].
  unfold hstep_exp6_scale, hstep_exp6_add. cbn. f_equal; ring.
Defined.

Lemma hstep_exp6_scale_mul : forall (k1 k2 : Z) (a : hstep_exp6),
  hstep_exp6_scale (k1 * k2)%Z a = hstep_exp6_scale k2 (hstep_exp6_scale k1 a).
Proof.
  intros k1 k2 [a2 a3 a5 a7 a11 a13].
  unfold hstep_exp6_scale. cbn. f_equal; ring.
Defined.

Lemma hstep_pow6_zero : hstep_pow6 hstep_exp6_zero = 1%Z.
Proof. reflexivity. Defined.

Lemma hstep_pow6_add : forall a b : hstep_exp6,
  hstep_exp6_nonneg a -> hstep_exp6_nonneg b ->
  hstep_pow6 (hstep_exp6_add a b) = (hstep_pow6 a * hstep_pow6 b)%Z.
Proof.
  intros [a2 a3 a5 a7 a11 a13] [b2 b3 b5 b7 b11 b13] Ha Hb.
  unfold hstep_exp6_nonneg, hstep_pow6, hstep_exp6_add in *. cbn in *.
  rewrite !Z.pow_add_r by lia. ring.
Defined.

Lemma hstep_pow6_scale : forall (k : Z) (a : hstep_exp6),
  (0 <= k)%Z -> hstep_exp6_nonneg a ->
  hstep_pow6 (hstep_exp6_scale k a) = Z.pow (hstep_pow6 a) k.
Proof.
  intros k [a2 a3 a5 a7 a11 a13] Hk Ha.
  unfold hstep_exp6_nonneg, hstep_pow6, hstep_exp6_scale in *. cbn in *.
  rewrite !Z.pow_mul_l.
  rewrite <- !Z.pow_mul_r by lia.
  rewrite (Z.mul_comm a2 k), (Z.mul_comm a3 k), (Z.mul_comm a5 k),
          (Z.mul_comm a7 k), (Z.mul_comm a11 k), (Z.mul_comm a13 k).
  reflexivity.
Defined.

Lemma hstep_pow6_pos : forall a : hstep_exp6,
  hstep_exp6_nonneg a -> (0 < hstep_pow6 a)%Z.
Proof.
  intros [a2 a3 a5 a7 a11 a13] [H2 [H3 [H5 [H7 [H11 H13]]]]].
  unfold hstep_pow6. cbn.
  pose proof (Z.pow_pos_nonneg 2 a2 ltac:(lia) H2) as P2.
  pose proof (Z.pow_pos_nonneg 3 a3 ltac:(lia) H3) as P3.
  pose proof (Z.pow_pos_nonneg 5 a5 ltac:(lia) H5) as P5.
  pose proof (Z.pow_pos_nonneg 7 a7 ltac:(lia) H7) as P7.
  pose proof (Z.pow_pos_nonneg 11 a11 ltac:(lia) H11) as P11.
  pose proof (Z.pow_pos_nonneg 13 a13 ltac:(lia) H13) as P13.
  repeat apply Z.mul_pos_pos; assumption.
Defined.

Definition hstep_sum_exp6P (tbl6 : list (Z * Z * hstep_exp6)) (Kz : Z) : hstep_exp6 :=
  fold_right (fun row acc =>
    match row with
    | (d, w, e) => hstep_exp6_add (hstep_exp6_scale (hstep_posZ w * (Kz / d))%Z e) acc
    end) hstep_exp6_zero tbl6.

Definition hstep_sum_exp6N (tbl6 : list (Z * Z * hstep_exp6)) (Kz : Z) : hstep_exp6 :=
  fold_right (fun row acc =>
    match row with
    | (d, w, e) => hstep_exp6_add (hstep_exp6_scale (hstep_negZ w * (Kz / d))%Z e) acc
    end) hstep_exp6_zero tbl6.

Lemma hstep_sum_exp6P_nonneg : forall (tbl6 : list (Z * Z * hstep_exp6)) (Kz : Z),
  (0 <= Kz)%Z ->
  Forall (fun row => match row with (d, _, e) => (0 < d)%Z /\ hstep_exp6_nonneg e end) tbl6 ->
  hstep_exp6_nonneg (hstep_sum_exp6P tbl6 Kz).
Proof.
  intros tbl6 Kz HK Hfa.
  induction Hfa as [| [[d w] e] rest [Hd He] Hrest IH].
  - unfold hstep_sum_exp6P, hstep_exp6_zero, hstep_exp6_nonneg. cbn. lia.
  - unfold hstep_sum_exp6P in *. cbn [fold_right].
    apply hstep_exp6_add_nonneg; [| exact IH].
    apply hstep_exp6_scale_nonneg; [| exact He].
    unfold hstep_posZ.
    pose proof (Z.div_pos Kz d HK Hd) as Hdiv. nia.
Defined.

Lemma hstep_sum_exp6N_nonneg : forall (tbl6 : list (Z * Z * hstep_exp6)) (Kz : Z),
  (0 <= Kz)%Z ->
  Forall (fun row => match row with (d, _, e) => (0 < d)%Z /\ hstep_exp6_nonneg e end) tbl6 ->
  hstep_exp6_nonneg (hstep_sum_exp6N tbl6 Kz).
Proof.
  intros tbl6 Kz HK Hfa.
  induction Hfa as [| [[d w] e] rest [Hd He] Hrest IH].
  - unfold hstep_sum_exp6N, hstep_exp6_zero, hstep_exp6_nonneg. cbn. lia.
  - unfold hstep_sum_exp6N in *. cbn [fold_right].
    apply hstep_exp6_add_nonneg; [| exact IH].
    apply hstep_exp6_scale_nonneg; [| exact He].
    unfold hstep_negZ.
    pose proof (Z.div_pos Kz d HK Hd) as Hdiv. nia.
Defined.

Lemma hstep_baseP_ZZ_pow6 : forall (tbl6 : list (Z * Z * hstep_exp6)) (xz Kz : Z),
  (0 <= xz)%Z -> (0 <= Kz)%Z ->
  Forall (fun row =>
    match row with (d, _, e) => (0 < d)%Z /\ hstep_exp6_nonneg e /\ d = hstep_pow6 e end) tbl6 ->
  hstep_baseP_ZZ (map fst tbl6) xz Kz =
  hstep_pow6 (hstep_exp6_scale xz (hstep_sum_exp6P tbl6 Kz)).
Proof.
  intros tbl6 xz Kz Hx HK Hfa.
  induction Hfa as [| [[d w] e] rest [Hd [He Hde]] Hrest IH].
  - cbn [map hstep_baseP_ZZ hstep_sum_exp6P fold_right].
    unfold hstep_exp6_scale, hstep_exp6_zero, hstep_pow6. cbn.
    rewrite !Z.mul_0_r. reflexivity.
  - cbn [map fst].
    change (hstep_baseP_ZZ ((d, w) :: map fst rest) xz Kz)
      with (Z.pow d (hstep_posZ w * (Kz / d) * xz) * hstep_baseP_ZZ (map fst rest) xz Kz)%Z.
    change (hstep_sum_exp6P ((d, w, e) :: rest) Kz)
      with (hstep_exp6_add (hstep_exp6_scale (hstep_posZ w * (Kz / d))%Z e) (hstep_sum_exp6P rest Kz)).
    rewrite IH.
    assert (Hc0 : (0 <= hstep_posZ w * (Kz / d))%Z).
    { unfold hstep_posZ. pose proof (Z.div_pos Kz d HK Hd) as Hdiv. nia. }
    assert (Htail_nn : hstep_exp6_nonneg (hstep_sum_exp6P rest Kz)).
    { apply hstep_sum_exp6P_nonneg; [exact HK |].
      eapply Forall_impl; [| exact Hrest].
      intros [[d' w'] e'] [Hd' [He' _]]. split; assumption. }
    rewrite Hde at 1.
    rewrite <- (hstep_pow6_scale (hstep_posZ w * (Kz / d) * xz)%Z e ltac:(nia) He).
    assert (Hhead_nn : hstep_exp6_nonneg (hstep_exp6_scale (hstep_posZ w * (Kz / d) * xz)%Z e))
      by (apply hstep_exp6_scale_nonneg; [nia | exact He]).
    assert (Htail_sc_nn : hstep_exp6_nonneg (hstep_exp6_scale xz (hstep_sum_exp6P rest Kz)))
      by (apply hstep_exp6_scale_nonneg; [exact Hx | exact Htail_nn]).
    rewrite <- (hstep_pow6_add _ _ Hhead_nn Htail_sc_nn).
    f_equal.
    rewrite hstep_exp6_scale_add, hstep_exp6_scale_mul. reflexivity.
Defined.

Lemma hstep_baseN_ZZ_pow6 : forall (tbl6 : list (Z * Z * hstep_exp6)) (xz Kz : Z),
  (0 <= xz)%Z -> (0 <= Kz)%Z ->
  Forall (fun row =>
    match row with (d, _, e) => (0 < d)%Z /\ hstep_exp6_nonneg e /\ d = hstep_pow6 e end) tbl6 ->
  hstep_baseN_ZZ (map fst tbl6) xz Kz =
  hstep_pow6 (hstep_exp6_scale xz (hstep_sum_exp6N tbl6 Kz)).
Proof.
  intros tbl6 xz Kz Hx HK Hfa.
  induction Hfa as [| [[d w] e] rest [Hd [He Hde]] Hrest IH].
  - cbn [map hstep_baseN_ZZ hstep_sum_exp6N fold_right].
    unfold hstep_exp6_scale, hstep_exp6_zero, hstep_pow6. cbn.
    rewrite !Z.mul_0_r. reflexivity.
  - cbn [map fst].
    change (hstep_baseN_ZZ ((d, w) :: map fst rest) xz Kz)
      with (Z.pow d (hstep_negZ w * (Kz / d) * xz) * hstep_baseN_ZZ (map fst rest) xz Kz)%Z.
    change (hstep_sum_exp6N ((d, w, e) :: rest) Kz)
      with (hstep_exp6_add (hstep_exp6_scale (hstep_negZ w * (Kz / d))%Z e) (hstep_sum_exp6N rest Kz)).
    rewrite IH.
    assert (Hc0 : (0 <= hstep_negZ w * (Kz / d))%Z).
    { unfold hstep_negZ. pose proof (Z.div_pos Kz d HK Hd) as Hdiv. nia. }
    assert (Htail_nn : hstep_exp6_nonneg (hstep_sum_exp6N rest Kz)).
    { apply hstep_sum_exp6N_nonneg; [exact HK |].
      eapply Forall_impl; [| exact Hrest].
      intros [[d' w'] e'] [Hd' [He' _]]. split; assumption. }
    rewrite Hde at 1.
    rewrite <- (hstep_pow6_scale (hstep_negZ w * (Kz / d) * xz)%Z e ltac:(nia) He).
    assert (Hhead_nn : hstep_exp6_nonneg (hstep_exp6_scale (hstep_negZ w * (Kz / d) * xz)%Z e))
      by (apply hstep_exp6_scale_nonneg; [nia | exact He]).
    assert (Htail_sc_nn : hstep_exp6_nonneg (hstep_exp6_scale xz (hstep_sum_exp6N rest Kz)))
      by (apply hstep_exp6_scale_nonneg; [exact Hx | exact Htail_nn]).
    rewrite <- (hstep_pow6_add _ _ Hhead_nn Htail_sc_nn).
    f_equal.
    rewrite hstep_exp6_scale_add, hstep_exp6_scale_mul. reflexivity.
Defined.

Definition hstep_fact6_table : list (Z * Z * hstep_exp6) :=
  (1%Z, (1000000)%Z, mk_exp6 0%Z 0%Z 0%Z 0%Z 0%Z 0%Z) :: (2%Z, (-1000000)%Z, mk_exp6 1%Z 0%Z 0%Z 0%Z 0%Z 0%Z) ::
  (3%Z, (-1000000)%Z, mk_exp6 0%Z 1%Z 0%Z 0%Z 0%Z 0%Z) :: (5%Z, (-1000000)%Z, mk_exp6 0%Z 0%Z 1%Z 0%Z 0%Z 0%Z) ::
  (6%Z, (1000000)%Z, mk_exp6 1%Z 1%Z 0%Z 0%Z 0%Z 0%Z) :: (7%Z, (-1000000)%Z, mk_exp6 0%Z 0%Z 0%Z 1%Z 0%Z 0%Z) ::
  (10%Z, (1000000)%Z, mk_exp6 1%Z 0%Z 1%Z 0%Z 0%Z 0%Z) :: (11%Z, (-1000000)%Z, mk_exp6 0%Z 0%Z 0%Z 0%Z 1%Z 0%Z) ::
  (13%Z, (-1000000)%Z, mk_exp6 0%Z 0%Z 0%Z 0%Z 0%Z 1%Z) :: (14%Z, (1000000)%Z, mk_exp6 1%Z 0%Z 0%Z 1%Z 0%Z 0%Z) ::
  (15%Z, (1000000)%Z, mk_exp6 0%Z 1%Z 1%Z 0%Z 0%Z 0%Z) :: (18%Z, (-1000000)%Z, mk_exp6 1%Z 2%Z 0%Z 0%Z 0%Z 0%Z) ::
  (20%Z, (-1000000)%Z, mk_exp6 2%Z 0%Z 1%Z 0%Z 0%Z 0%Z) :: (21%Z, (1000000)%Z, mk_exp6 0%Z 1%Z 0%Z 1%Z 0%Z 0%Z) ::
  (22%Z, (1000000)%Z, mk_exp6 1%Z 0%Z 0%Z 0%Z 1%Z 0%Z) :: (24%Z, (-1000000)%Z, mk_exp6 3%Z 1%Z 0%Z 0%Z 0%Z 0%Z) ::
  (26%Z, (1000000)%Z, mk_exp6 1%Z 0%Z 0%Z 0%Z 0%Z 1%Z) :: (30%Z, (-2000000)%Z, mk_exp6 1%Z 1%Z 1%Z 0%Z 0%Z 0%Z) ::
  (35%Z, (1000000)%Z, mk_exp6 0%Z 0%Z 1%Z 1%Z 0%Z 0%Z) :: (36%Z, (1000000)%Z, mk_exp6 2%Z 2%Z 0%Z 0%Z 0%Z 0%Z) ::
  (39%Z, (205578)%Z, mk_exp6 0%Z 1%Z 0%Z 0%Z 0%Z 1%Z) :: (40%Z, (794422)%Z, mk_exp6 3%Z 0%Z 1%Z 0%Z 0%Z 0%Z) ::
  (42%Z, (-2000000)%Z, mk_exp6 1%Z 1%Z 0%Z 1%Z 0%Z 0%Z) :: (44%Z, (-1000000)%Z, mk_exp6 2%Z 0%Z 0%Z 0%Z 1%Z 0%Z) ::
  (55%Z, (1000000)%Z, mk_exp6 0%Z 0%Z 1%Z 0%Z 1%Z 0%Z) :: (63%Z, (-1000000)%Z, mk_exp6 0%Z 2%Z 0%Z 1%Z 0%Z 0%Z) ::
  (65%Z, (1000000)%Z, mk_exp6 0%Z 0%Z 1%Z 0%Z 0%Z 1%Z) :: (70%Z, (-2000000)%Z, mk_exp6 1%Z 0%Z 1%Z 1%Z 0%Z 0%Z) ::
  (78%Z, (-205578)%Z, mk_exp6 1%Z 1%Z 0%Z 0%Z 0%Z 1%Z) :: (84%Z, (-277734)%Z, mk_exp6 2%Z 1%Z 0%Z 1%Z 0%Z 0%Z) ::
  (88%Z, (483312)%Z, mk_exp6 3%Z 0%Z 0%Z 0%Z 1%Z 0%Z) :: (90%Z, (1000000)%Z, mk_exp6 1%Z 2%Z 1%Z 0%Z 0%Z 0%Z) ::
  (91%Z, (2000000)%Z, mk_exp6 0%Z 0%Z 0%Z 1%Z 0%Z 1%Z) :: (99%Z, (1000000)%Z, mk_exp6 0%Z 2%Z 0%Z 0%Z 1%Z 0%Z) ::
  (104%Z, (-794422)%Z, mk_exp6 3%Z 0%Z 0%Z 0%Z 0%Z 1%Z) :: (105%Z, (-2205578)%Z, mk_exp6 0%Z 1%Z 1%Z 1%Z 0%Z 0%Z) ::
  (110%Z, (-2402378)%Z, mk_exp6 1%Z 0%Z 1%Z 0%Z 1%Z 0%Z) :: (117%Z, (311110)%Z, mk_exp6 0%Z 2%Z 0%Z 0%Z 0%Z 1%Z) ::
  (120%Z, (1091269)%Z, mk_exp6 3%Z 1%Z 1%Z 0%Z 0%Z 0%Z) :: (126%Z, (3000000)%Z, mk_exp6 1%Z 2%Z 0%Z 1%Z 0%Z 0%Z) ::
  (130%Z, (-2000000)%Z, mk_exp6 1%Z 0%Z 1%Z 0%Z 0%Z 1%Z) :: (140%Z, (386522)%Z, mk_exp6 2%Z 0%Z 1%Z 1%Z 0%Z 0%Z) ::
  (143%Z, (1613478)%Z, mk_exp6 0%Z 0%Z 0%Z 0%Z 1%Z 1%Z) :: (154%Z, (-219841)%Z, mk_exp6 1%Z 0%Z 0%Z 1%Z 1%Z 0%Z) ::
  (156%Z, (-574581)%Z, mk_exp6 2%Z 1%Z 0%Z 0%Z 0%Z 1%Z) :: (165%Z, (-1000000)%Z, mk_exp6 0%Z 1%Z 1%Z 0%Z 1%Z 0%Z) ::
  (168%Z, (1277734)%Z, mk_exp6 3%Z 1%Z 0%Z 1%Z 0%Z 0%Z) :: (180%Z, (-483312)%Z, mk_exp6 2%Z 2%Z 1%Z 0%Z 0%Z 0%Z) ::
  (182%Z, (-2000000)%Z, mk_exp6 1%Z 0%Z 0%Z 1%Z 0%Z 1%Z) :: (195%Z, (-394321)%Z, mk_exp6 0%Z 1%Z 1%Z 0%Z 0%Z 1%Z) ::
  (198%Z, (-1811257)%Z, mk_exp6 1%Z 2%Z 0%Z 0%Z 1%Z 0%Z) :: (210%Z, (5205578)%Z, mk_exp6 1%Z 1%Z 1%Z 1%Z 0%Z 0%Z) ::
  (220%Z, (3402378)%Z, mk_exp6 2%Z 0%Z 1%Z 0%Z 1%Z 0%Z) :: (231%Z, (-2000000)%Z, mk_exp6 0%Z 1%Z 0%Z 1%Z 1%Z 0%Z) ::
  (234%Z, (-196800)%Z, mk_exp6 1%Z 2%Z 0%Z 0%Z 0%Z 1%Z) :: (252%Z, (-2722266)%Z, mk_exp6 2%Z 2%Z 0%Z 1%Z 0%Z 0%Z) ::
  (260%Z, (1000000)%Z, mk_exp6 2%Z 0%Z 1%Z 0%Z 0%Z 1%Z) :: (264%Z, (516688)%Z, mk_exp6 3%Z 1%Z 0%Z 0%Z 1%Z 0%Z) ::
  (273%Z, (-2205578)%Z, mk_exp6 0%Z 1%Z 0%Z 1%Z 0%Z 1%Z) :: (280%Z, (193009)%Z, mk_exp6 3%Z 0%Z 1%Z 1%Z 0%Z 0%Z) ::
  (286%Z, (-987431)%Z, mk_exp6 1%Z 0%Z 0%Z 0%Z 1%Z 1%Z) :: (308%Z, (219841)%Z, mk_exp6 2%Z 0%Z 0%Z 1%Z 1%Z 0%Z) ::
  (312%Z, (1369003)%Z, mk_exp6 3%Z 1%Z 0%Z 0%Z 0%Z 1%Z) :: (315%Z, (1205578)%Z, mk_exp6 0%Z 2%Z 1%Z 1%Z 0%Z 0%Z) ::
  (330%Z, (2607957)%Z, mk_exp6 1%Z 1%Z 1%Z 0%Z 1%Z 0%Z) :: (360%Z, (-1402378)%Z, mk_exp6 3%Z 2%Z 1%Z 0%Z 0%Z 0%Z) ::
  (385%Z, (-718645)%Z, mk_exp6 0%Z 0%Z 1%Z 1%Z 1%Z 0%Z) :: (390%Z, (732601)%Z, mk_exp6 1%Z 1%Z 1%Z 0%Z 0%Z 1%Z) ::
  (396%Z, (191622)%Z, mk_exp6 2%Z 2%Z 0%Z 0%Z 1%Z 0%Z) :: (420%Z, (-108788)%Z, mk_exp6 2%Z 1%Z 1%Z 1%Z 0%Z 0%Z) ::
  (429%Z, (-819056)%Z, mk_exp6 0%Z 1%Z 0%Z 0%Z 1%Z 1%Z) :: (440%Z, (-3277734)%Z, mk_exp6 3%Z 0%Z 1%Z 0%Z 1%Z 0%Z) ::
  (455%Z, (-2000000)%Z, mk_exp6 0%Z 0%Z 1%Z 1%Z 0%Z 1%Z) :: (462%Z, (2588360)%Z, mk_exp6 1%Z 1%Z 0%Z 1%Z 1%Z 0%Z) ::
  (468%Z, (1000000)%Z, mk_exp6 2%Z 2%Z 0%Z 0%Z 0%Z 1%Z) :: (495%Z, (-75412)%Z, mk_exp6 0%Z 2%Z 1%Z 0%Z 1%Z 0%Z) ::
  (504%Z, (487053)%Z, mk_exp6 3%Z 2%Z 0%Z 1%Z 0%Z 0%Z) :: (520%Z, (1000000)%Z, mk_exp6 3%Z 0%Z 1%Z 0%Z 0%Z 1%Z) ::
  (546%Z, (4234004)%Z, mk_exp6 1%Z 1%Z 0%Z 1%Z 0%Z 1%Z) :: (572%Z, (373953)%Z, mk_exp6 2%Z 0%Z 0%Z 0%Z 1%Z 1%Z) ::
  (585%Z, (155368)%Z, mk_exp6 0%Z 2%Z 1%Z 0%Z 0%Z 1%Z) :: (616%Z, (-1466477)%Z, mk_exp6 3%Z 0%Z 0%Z 1%Z 1%Z 0%Z) ::
  (630%Z, (-4296847)%Z, mk_exp6 1%Z 2%Z 1%Z 1%Z 0%Z 0%Z) :: (660%Z, (-2519652)%Z, mk_exp6 2%Z 1%Z 1%Z 0%Z 1%Z 0%Z) ::
  (693%Z, (1000000)%Z, mk_exp6 0%Z 2%Z 0%Z 1%Z 1%Z 0%Z) :: (728%Z, (1794422)%Z, mk_exp6 3%Z 0%Z 0%Z 1%Z 0%Z 1%Z) ::
  (770%Z, (1066094)%Z, mk_exp6 1%Z 0%Z 1%Z 1%Z 1%Z 0%Z) :: (780%Z, (1236301)%Z, mk_exp6 2%Z 1%Z 1%Z 0%Z 0%Z 1%Z) ::
  (792%Z, (619635)%Z, mk_exp6 3%Z 2%Z 0%Z 0%Z 1%Z 0%Z) :: (819%Z, (894468)%Z, mk_exp6 0%Z 2%Z 0%Z 1%Z 0%Z 1%Z) ::
  (840%Z, (-2562012)%Z, mk_exp6 3%Z 1%Z 1%Z 1%Z 0%Z 0%Z) :: (910%Z, (1101056)%Z, mk_exp6 1%Z 0%Z 1%Z 1%Z 0%Z 1%Z) ::
  (924%Z, (264640)%Z, mk_exp6 2%Z 1%Z 0%Z 1%Z 1%Z 0%Z) :: (1001%Z, (-3172687)%Z, mk_exp6 0%Z 0%Z 0%Z 1%Z 1%Z 1%Z) ::
  (1092%Z, (-1939152)%Z, mk_exp6 2%Z 1%Z 0%Z 1%Z 0%Z 1%Z) :: (1155%Z, (633527)%Z, mk_exp6 0%Z 1%Z 1%Z 1%Z 1%Z 0%Z) ::
  (1260%Z, (1502425)%Z, mk_exp6 2%Z 2%Z 1%Z 1%Z 0%Z 0%Z) :: (1287%Z, (1063371)%Z, mk_exp6 0%Z 2%Z 0%Z 0%Z 1%Z 1%Z) ::
  (1320%Z, (929259)%Z, mk_exp6 3%Z 1%Z 1%Z 0%Z 1%Z 0%Z) :: (1365%Z, (1805477)%Z, mk_exp6 0%Z 1%Z 1%Z 1%Z 0%Z 1%Z) ::
  (1386%Z, (45745)%Z, mk_exp6 1%Z 2%Z 0%Z 1%Z 1%Z 0%Z) :: (1430%Z, (848487)%Z, mk_exp6 1%Z 0%Z 1%Z 0%Z 1%Z 1%Z) ::
  (1540%Z, (-2707420)%Z, mk_exp6 2%Z 0%Z 1%Z 1%Z 1%Z 0%Z) :: (1560%Z, (-1955096)%Z, mk_exp6 3%Z 1%Z 1%Z 0%Z 0%Z 1%Z) ::
  (1638%Z, (-523470)%Z, mk_exp6 1%Z 2%Z 0%Z 1%Z 0%Z 1%Z) :: (1980%Z, (73427)%Z, mk_exp6 2%Z 2%Z 1%Z 0%Z 1%Z 0%Z) ::
  (2002%Z, (3207271)%Z, mk_exp6 1%Z 0%Z 0%Z 1%Z 1%Z 1%Z) :: (2145%Z, (-701158)%Z, mk_exp6 0%Z 1%Z 1%Z 0%Z 1%Z 1%Z) ::
  (2310%Z, (-597013)%Z, mk_exp6 1%Z 1%Z 1%Z 1%Z 1%Z 0%Z) :: (2520%Z, (218627)%Z, mk_exp6 3%Z 2%Z 1%Z 1%Z 0%Z 0%Z) ::
  (2574%Z, (91909)%Z, mk_exp6 1%Z 2%Z 0%Z 0%Z 1%Z 1%Z) :: (2730%Z, (-3063059)%Z, mk_exp6 1%Z 1%Z 1%Z 1%Z 0%Z 1%Z) ::
  (2772%Z, (-43821)%Z, mk_exp6 2%Z 2%Z 0%Z 1%Z 1%Z 0%Z) :: (3080%Z, (1167780)%Z, mk_exp6 3%Z 0%Z 1%Z 1%Z 1%Z 0%Z) ::
  (3465%Z, (427269)%Z, mk_exp6 0%Z 2%Z 1%Z 1%Z 1%Z 0%Z) :: (3640%Z, (-2616536)%Z, mk_exp6 3%Z 0%Z 1%Z 1%Z 0%Z 1%Z) ::
  (3960%Z, (-1589734)%Z, mk_exp6 3%Z 2%Z 1%Z 0%Z 1%Z 0%Z) :: (4095%Z, (-298593)%Z, mk_exp6 0%Z 2%Z 1%Z 1%Z 0%Z 1%Z) ::
  (4290%Z, (-1006349)%Z, mk_exp6 1%Z 1%Z 1%Z 0%Z 1%Z 1%Z) :: (6006%Z, (-1836980)%Z, mk_exp6 1%Z 1%Z 0%Z 1%Z 1%Z 1%Z) ::
  (6435%Z, (-234346)%Z, mk_exp6 0%Z 2%Z 1%Z 0%Z 1%Z 1%Z) :: (6552%Z, (-434282)%Z, mk_exp6 3%Z 2%Z 0%Z 1%Z 0%Z 1%Z) ::
  (8008%Z, (177542)%Z, mk_exp6 3%Z 0%Z 0%Z 1%Z 1%Z 1%Z) :: (10920%Z, (2466174)%Z, mk_exp6 3%Z 1%Z 1%Z 1%Z 0%Z 1%Z) ::
  (12870%Z, (-428428)%Z, mk_exp6 1%Z 2%Z 1%Z 0%Z 1%Z 1%Z) :: (18018%Z, (-870478)%Z, mk_exp6 1%Z 2%Z 0%Z 1%Z 1%Z 1%Z) ::
  (20020%Z, (-587950)%Z, mk_exp6 2%Z 0%Z 1%Z 1%Z 1%Z 1%Z) :: (27720%Z, (-1220010)%Z, mk_exp6 3%Z 2%Z 1%Z 1%Z 1%Z 0%Z) ::
  (40040%Z, (-1327486)%Z, mk_exp6 3%Z 0%Z 1%Z 1%Z 1%Z 1%Z) :: (45045%Z, (-1373945)%Z, mk_exp6 0%Z 2%Z 1%Z 1%Z 1%Z 1%Z) ::
  (72072%Z, (-1595971)%Z, mk_exp6 3%Z 2%Z 0%Z 1%Z 1%Z 1%Z) :: (120120%Z, (-1522774)%Z, mk_exp6 3%Z 1%Z 1%Z 1%Z 1%Z 1%Z) ::
  (180180%Z, (-1088091)%Z, mk_exp6 2%Z 2%Z 1%Z 1%Z 1%Z 1%Z) :: (360360%Z, (-3387801)%Z, mk_exp6 3%Z 2%Z 1%Z 1%Z 1%Z 1%Z) ::
  nil.

Lemma hstep_fact6_fst_eq : map fst hstep_fact6_table = hstep_tableZZ.
Proof. vm_compute. reflexivity. Defined.

Definition hstep_fact6_ok_b (tbl6 : list (Z * Z * hstep_exp6)) : bool :=
  forallb (fun row =>
    match row with
    | (d, _, e) =>
        andb (Z.ltb 0%Z d)
             (andb (Z.leb 0%Z (e6_2 e))
                   (andb (Z.leb 0%Z (e6_3 e))
                         (andb (Z.leb 0%Z (e6_5 e))
                               (andb (Z.leb 0%Z (e6_7 e))
                                     (andb (Z.leb 0%Z (e6_11 e))
                                           (andb (Z.leb 0%Z (e6_13 e))
                                                 (Z.eqb d (hstep_pow6 e))))))))
    end) tbl6.

Lemma hstep_fact6_ok_true : hstep_fact6_ok_b hstep_fact6_table = true.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_fact6_ok_Forall :
  Forall (fun row =>
    match row with (d, _, e) => (0 < d)%Z /\ hstep_exp6_nonneg e /\ d = hstep_pow6 e end)
    hstep_fact6_table.
Proof.
  apply Forall_forall.
  intros [[d w] e] Hin.
  pose proof hstep_fact6_ok_true as Ht.
  unfold hstep_fact6_ok_b in Ht.
  pose proof (proj1 (forallb_forall _ hstep_fact6_table) Ht ((d, w), e) Hin) as Hb.
  rewrite !Bool.andb_true_iff in Hb.
  destruct Hb as [Hd [H2 [H3 [H5 [H7 [H11 [H13 Heq]]]]]]].
  apply Z.ltb_lt in Hd.
  apply Z.leb_le in H2. apply Z.leb_le in H3. apply Z.leb_le in H5.
  apply Z.leb_le in H7. apply Z.leb_le in H11. apply Z.leb_le in H13.
  apply Z.eqb_eq in Heq.
  split; [exact Hd | split; [| exact Heq]].
  unfold hstep_exp6_nonneg. lia.
Defined.

Definition hstep_exp6_Pval : hstep_exp6 :=
  mk_exp6 285952572423%Z 194395519103%Z 123102611032%Z
          94245693015%Z 47600967040%Z 46437337339%Z.

Definition hstep_exp6_Nval : hstep_exp6 :=
  mk_exp6 425560639751%Z 278493602828%Z 162999357767%Z
          118118697485%Z 67954681003%Z 53182145344%Z.

Definition hstep_exp6_Dval : hstep_exp6 :=
  mk_exp6 139608067328%Z 84098083725%Z 39896746735%Z
          23873004470%Z 20353713963%Z 6744808005%Z.

Lemma hstep_sum_exp6P_val :
  hstep_sum_exp6P hstep_fact6_table 360360%Z = hstep_exp6_Pval.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_sum_exp6N_val :
  hstep_sum_exp6N hstep_fact6_table 360360%Z = hstep_exp6_Nval.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_exp6_N_eq_add :
  hstep_exp6_Nval = hstep_exp6_add hstep_exp6_Pval hstep_exp6_Dval.
Proof. reflexivity. Defined.

Definition hstep_13smooth_base : Z := hstep_pow6 hstep_exp6_Dval.

Lemma hstep_13smooth_base_def :
  hstep_13smooth_base = hstep_pow6 hstep_exp6_Dval.
Proof. reflexivity. Defined.

Local Opaque hstep_13smooth_base.

Lemma hstep_baseP_Z_val : forall x : nat,
  hstep_baseP_Z hstep_csZ x 360360 =
  hstep_pow6 (hstep_exp6_scale (Z.of_nat x) hstep_exp6_Pval).
Proof.
  intro x.
  etransitivity; [apply (hstep_baseP_Z_eq_ZZ hstep_csZ x 360360 hstep_csZ_divides) |].
  rewrite hstep_csZ_to_ZZ, hstep_Z_of_nat_360360, <- hstep_fact6_fst_eq.
  etransitivity;
    [apply hstep_baseP_ZZ_pow6; [apply Nat2Z.is_nonneg | clear; lia | exact hstep_fact6_ok_Forall] |].
  rewrite hstep_sum_exp6P_val. reflexivity.
Defined.

Lemma hstep_baseN_Z_val : forall x : nat,
  hstep_baseN_Z hstep_csZ x 360360 =
  hstep_pow6 (hstep_exp6_scale (Z.of_nat x) hstep_exp6_Nval).
Proof.
  intro x.
  etransitivity; [apply (hstep_baseN_Z_eq_ZZ hstep_csZ x 360360 hstep_csZ_divides) |].
  rewrite hstep_csZ_to_ZZ, hstep_Z_of_nat_360360, <- hstep_fact6_fst_eq.
  etransitivity;
    [apply hstep_baseN_ZZ_pow6; [apply Nat2Z.is_nonneg | clear; lia | exact hstep_fact6_ok_Forall] |].
  rewrite hstep_sum_exp6N_val. reflexivity.
Defined.

Lemma hstep_baseN_eq_baseP_mul : forall x : nat,
  hstep_baseN_Z hstep_csZ x 360360 =
  (hstep_baseP_Z hstep_csZ x 360360 * Z.pow hstep_13smooth_base (Z.of_nat x))%Z.
Proof.
  intro x.
  rewrite hstep_baseN_Z_val, hstep_baseP_Z_val, hstep_exp6_N_eq_add.
  assert (HPnn : hstep_exp6_nonneg hstep_exp6_Pval)
    by (unfold hstep_exp6_nonneg, hstep_exp6_Pval; cbn; lia).
  assert (HDnn : hstep_exp6_nonneg hstep_exp6_Dval)
    by (unfold hstep_exp6_nonneg, hstep_exp6_Dval; cbn; lia).
  rewrite hstep_exp6_scale_add.
  rewrite hstep_pow6_add
    by (apply hstep_exp6_scale_nonneg; [apply Nat2Z.is_nonneg | assumption]).
  rewrite (hstep_pow6_scale (Z.of_nat x) hstep_exp6_Dval (Nat2Z.is_nonneg x) HDnn).
  rewrite <- hstep_13smooth_base_def.
  reflexivity.
Defined.

Lemma hstep_baseP_Z_pos : forall x : nat,
  (0 < hstep_baseP_Z hstep_csZ x 360360)%Z.
Proof.
  intro x.
  rewrite hstep_baseP_Z_val.
  apply hstep_pow6_pos.
  apply hstep_exp6_scale_nonneg; [apply Nat2Z.is_nonneg |].
  unfold hstep_exp6_nonneg, hstep_exp6_Pval. cbn. clear. lia.
Defined.

Lemma hstep_wtu_no_rho : forall x : nat,
  (500000 <= x)%nat ->
  (wtuLP hstep_csZ x 1 360360
   <= wtuRP hstep_csZ x 1 360360
      * rsT_qpow_nat (rsTiq x 1) (360360 * (wtuPm hstep_csZ + wtuMn hstep_csZ)))%Q.
Proof.
  intros x Hx5.
  pose proof (proj1 (Nat2Z.inj_le 500000 x) Hx5) as HxZ.
  rewrite hstep_Z_of_nat_500000 in HxZ.
  assert (Hx360 : (360360 <= x)%nat).
  { apply (proj2 (Nat2Z.inj_le 360360 x)). rewrite hstep_Z_of_nat_360360. clear - HxZ. lia. }
  assert (Hx1 : (1 <= x)%nat).
  { apply (proj2 (Nat2Z.inj_le 1 x)). change (Z.of_nat 1) with 1%Z. clear - HxZ. lia. }
  assert (HK1 : (1 <= 360360)%nat).
  { apply (proj2 (Nat2Z.inj_le 1 360360)).
    change (Z.of_nat 1) with 1%Z. rewrite hstep_Z_of_nat_360360. clear. lia. }
  assert (Hentry : forall c : nat * Z, In c hstep_csZ ->
    prod (rsTnatLeT 1 (fst c))
      (prod (rsTnatLeT (1 * fst c) x) (rsTnatDvdT (1 * fst c) (x * 360360)))).
  { intros c Hin.
    pose proof (proj1 (Forall_forall _ hstep_csZ) hstep_csZ_divides c Hin)
      as [[Hc1 Hc360] Hcdvd].
    apply pair; [apply rsTnatLeT_of_le; exact Hc1 |].
    apply pair.
    - rewrite Nat.mul_1_l. apply rsTnatLeT_of_le.
      apply (proj2 (Nat2Z.inj_le (fst c) x)).
      pose proof (proj1 (Nat2Z.inj_le (fst c) 360360) Hc360) as HcZ.
      rewrite hstep_Z_of_nat_360360 in HcZ. clear - HcZ HxZ. lia.
    - rewrite Nat.mul_1_l. apply rsTnatDvdT_of_dvd.
      destruct Hcdvd as [q Hq].
      exists (x * q)%nat. rewrite Hq, Nat.mul_assoc. reflexivity. }
  destruct (hstep_wtu_balance x) as [HEp [_ [HPm [_ HGfun]]]].
  pose proof (HGfun Hx360) as HG.
  pose proof (hstep_exp_cmp_Z (Z.of_nat x)
                (Z.of_nat (wtuEp hstep_csZ x 1 360360))
                (Z.of_nat (wtuPm hstep_csZ))
                (Z.of_nat (wtuG hstep_csZ x 1 360360))
                HxZ HEp HPm HG) as [HsubZ HexpZ].
  assert (Hsub : (360360 * wtuPm hstep_csZ <= wtuEp hstep_csZ x 1 360360)%nat).
  { apply (proj2 (Nat2Z.inj_le _ _)).
    rewrite Nat2Z.inj_mul, hstep_Z_of_nat_360360. exact HsubZ. }
  assert (Hexp : ((x + 1) * wtuG hstep_csZ x 1 360360
                  <= x * (wtuEp hstep_csZ x 1 360360 - 360360 * wtuPm hstep_csZ))%nat).
  { apply (proj2 (Nat2Z.inj_le _ _)).
    rewrite !Nat2Z.inj_mul, Nat2Z.inj_add, (Nat2Z.inj_sub _ _ Hsub), Nat2Z.inj_mul.
    change (Z.of_nat 1) with 1%Z.
    rewrite hstep_Z_of_nat_360360. exact HexpZ. }
  exact (hstep_wtu_no_rho_gen hstep_csZ x 360360 Hx1 HK1 Hentry (hstep_wtuEp_eq_Em x) Hexp).
Defined.

Lemma hstep_expX_eq :
  Z.of_nat (360360 * (wtuPm hstep_csZ + wtuMn hstep_csZ)) = (360360 * 169132032)%Z.
Proof.
  destruct (hstep_wtu_balance 0) as [_ [_ [HPm [HMn _]]]].
  etransitivity; [apply Nat2Z.inj_mul |].
  apply (f_equal2 Z.mul); [exact hstep_Z_of_nat_360360 |].
  etransitivity; [apply Nat2Z.inj_add |].
  transitivity (74281324 + 94850708)%Z;
    [apply (f_equal2 Z.add); [exact HPm | exact HMn] | reflexivity].
Defined.

Lemma hstep_Z_mul4_reassoc : forall a b c d : Z,
  ((a * b) * (c * d) = c * (d * a) * b)%Z.
Proof. intros a b c d. ring. Defined.

Lemma hstep_Z_master_combine : forall R FN FP BP BN base xz Kz E1 E2 : Z,
  (0 <= R)%Z -> (0 < FN)%Z -> (0 < BP)%Z ->
  (0 <= E1)%Z -> (0 <= Kz)%Z ->
  (Z.pow R E1 * FN <= FP)%Z ->
  (Z.pow FP Kz * BP <= Z.pow FN Kz * BN * Z.pow xz E2)%Z ->
  BN = (BP * Z.pow base xz)%Z ->
  (Z.pow R (E1 * Kz) <= Z.pow base xz * Z.pow xz E2)%Z.
Proof.
  intros R FN FP BP BN base xz Kz E1 E2 HR0 HFNpos HBPpos HE1 HKz Hrec Hno HBN.
  assert (HrecK : (Z.pow R (E1 * Kz) * Z.pow FN Kz <= Z.pow FP Kz)%Z).
  { assert (Hl0 : (0 <= Z.pow R E1 * FN)%Z).
    { apply Z.mul_nonneg_nonneg; [apply Z.pow_nonneg; exact HR0 | apply Z.lt_le_incl; exact HFNpos]. }
    pose proof (Z.pow_le_mono_l _ _ Kz (conj Hl0 Hrec)) as Hpow.
    rewrite Z.pow_mul_l in Hpow.
    rewrite <- Z.pow_mul_r in Hpow by assumption.
    exact Hpow. }
  assert (Hcomb :
    (Z.pow R (E1 * Kz) * (Z.pow FN Kz * BP)
     <= (Z.pow base xz * Z.pow xz E2) * (Z.pow FN Kz * BP))%Z).
  { apply (Z.le_trans _ (Z.pow FP Kz * BP)%Z).
    - rewrite Z.mul_assoc.
      apply (proj1 (Z.mul_le_mono_pos_r _ _ BP HBPpos)). exact HrecK.
    - rewrite hstep_Z_mul4_reassoc, <- HBN. exact Hno. }
  assert (HCpos : (0 < Z.pow FN Kz * BP)%Z).
  { apply Z.mul_pos_pos; [apply Z.pow_pos_nonneg; assumption | exact HBPpos]. }
  exact (proj2 (Z.mul_le_mono_pos_r _ _ _ HCpos) Hcomb).
Defined.

Theorem hstep_Z_master_mult : forall x : nat,
  (500000 <= x)%nat ->
  (Z.pow (Z.of_nat (rsTL_prod (map Lambda (seq (S (x / 60)) (x - x / 60)))))
         (1000000 * 360360)
   <= Z.pow hstep_13smooth_base (Z.of_nat x)
      * Z.pow (Z.of_nat x) (360360 * 169132032))%Z.
Proof.
  intros x Hx5.
  pose proof (hstep_wtu_no_rho_to_Z_gen hstep_csZ x 360360 (hstep_wtu_no_rho x Hx5)) as Hno.
  pose proof (proj1 (Nat2Z.inj_le _ _) (hstep_signed_mult_rec x Hx5)) as Hrec.
  rewrite Nat2Z.inj_mul, Nat2Z.inj_pow in Hrec.
  pose proof (hstep_Z_master_combine
                (Z.of_nat (rsTL_prod (map Lambda (seq (S (x / 60)) (x - x / 60)))))
                (Z.of_nat (hstep_factN_nat hstep_csZ x))
                (Z.of_nat (hstep_factP_nat hstep_csZ x))
                (hstep_baseP_Z hstep_csZ x 360360)
                (hstep_baseN_Z hstep_csZ x 360360)
                hstep_13smooth_base
                (Z.of_nat x)
                (Z.of_nat 360360)
                (Z.of_nat 1000000)
                (Z.of_nat (360360 * (wtuPm hstep_csZ + wtuMn hstep_csZ)))
                (Nat2Z.is_nonneg _)
                ltac:(pose proof (hstep_factN_nat_pos hstep_csZ x) as Hfn1; clear - Hfn1; lia)
                (hstep_baseP_Z_pos x)
                (Nat2Z.is_nonneg _)
                (Nat2Z.is_nonneg _)
                Hrec
                Hno
                (hstep_baseN_eq_baseP_mul x)) as Hres.
  rewrite hstep_Z_of_nat_1000000, hstep_Z_of_nat_360360, hstep_expX_eq in Hres.
  exact Hres.
Defined.

(* ==================== Section 4: six-prime pow2 scaling & log2 ratio ==================== *)

(* 64-bit rounded-up binary exponentiation: certifies p^e <= m * 2^s
   using only 64-bit multiplications and shifts, avoiding O(N^2) kernel
   reduction on 37000-bit positive numerals. *)

Definition hstep_norm_up (m : Z) : Z * Z :=
  let b := Z.log2 m in
  if Z.leb b 63%Z then (m, 0%Z)
  else let sh := (b - 63)%Z in ((Z.shiftr m sh + 1)%Z, sh).

Lemma hstep_norm_up_spec : forall m : Z,
  (0 <= m)%Z ->
  match hstep_norm_up m with
  | (m', sh) => (0 <= m' /\ 0 <= sh /\ m <= m' * Z.pow 2 sh)%Z
  end.
Proof.
  intros m Hm. unfold hstep_norm_up. cbv zeta.
  destruct (Z.leb (Z.log2 m) 63%Z) eqn:Hb.
  - change (Z.pow 2 0) with 1%Z. lia.
  - apply Z.leb_gt in Hb.
    set (sh := (Z.log2 m - 63)%Z).
    assert (Hsh : (0 <= sh)%Z) by (unfold sh; lia).
    rewrite Z.shiftr_div_pow2 by exact Hsh.
    assert (Hp2 : (0 < Z.pow 2 sh)%Z) by (apply Z.pow_pos_nonneg; lia).
    pose proof (Z.div_pos m (Z.pow 2 sh) Hm Hp2) as Hq0.
    pose proof (hstep_Z_div_bounds m (Z.pow 2 sh) Hp2) as [_ Hhi].
    lia.
Defined.

Definition hstep_mul_up (a b : Z * Z) : Z * Z :=
  match a, b with
  | (m1, s1), (m2, s2) =>
      match hstep_norm_up (m1 * m2)%Z with
      | (m', sh) => (m', (s1 + s2 + sh)%Z)
      end
  end.

Lemma hstep_mul_up_spec : forall (x y m1 s1 m2 s2 : Z),
  (0 <= x)%Z -> (0 <= y)%Z ->
  (0 <= m1)%Z -> (0 <= s1)%Z -> (x <= m1 * Z.pow 2 s1)%Z ->
  (0 <= m2)%Z -> (0 <= s2)%Z -> (y <= m2 * Z.pow 2 s2)%Z ->
  match hstep_mul_up (m1, s1) (m2, s2) with
  | (m', s') => (0 <= m' /\ 0 <= s' /\ x * y <= m' * Z.pow 2 s')%Z
  end.
Proof.
  intros x y m1 s1 m2 s2 Hx Hy Hm1 Hs1 Hle1 Hm2 Hs2 Hle2.
  unfold hstep_mul_up.
  pose proof (hstep_norm_up_spec (m1 * m2)%Z ltac:(nia)) as Hn.
  destruct (hstep_norm_up (m1 * m2)%Z) as [m' sh] eqn:En.
  try rewrite En in Hn.
  destruct Hn as [Hm' [Hsh Hmn]].
  split; [exact Hm' | split; [lia |]].
  assert (Hxy : (x * y <= (m1 * m2) * Z.pow 2 (s1 + s2))%Z).
  { rewrite Z.pow_add_r by lia.
    replace (m1 * m2 * (Z.pow 2 s1 * Z.pow 2 s2))%Z
      with ((m1 * Z.pow 2 s1) * (m2 * Z.pow 2 s2))%Z by ring.
    apply Z.mul_le_mono_nonneg; assumption. }
  apply (Z.le_trans _ _ _ Hxy).
  rewrite (Z.pow_add_r 2 (s1 + s2)%Z sh) by lia.
  replace (m' * (Z.pow 2 (s1 + s2) * Z.pow 2 sh))%Z
    with ((m' * Z.pow 2 sh) * Z.pow 2 (s1 + s2))%Z by ring.
  pose proof (Z.pow_nonneg 2 (s1 + s2)%Z ltac:(lia)) as Hp0.
  nia.
Defined.

Fixpoint hstep_pow_pos_up (base : Z * Z) (e : positive) : Z * Z :=
  match e with
  | xH => base
  | xO e' =>
      let r := hstep_pow_pos_up base e' in
      hstep_mul_up r r
  | xI e' =>
      let r := hstep_pow_pos_up base e' in
      hstep_mul_up base (hstep_mul_up r r)
  end.

Lemma hstep_pow_pos_up_spec : forall (p : Z) (e : positive),
  (0 <= p)%Z ->
  match hstep_pow_pos_up (p, 0%Z) e with
  | (m, s) => (0 <= m /\ 0 <= s /\ Z.pow p (Z.pos e) <= m * Z.pow 2 s)%Z
  end.
Proof.
  intros p e Hp.
  induction e as [e' IH | e' IH | ].
  - cbn [hstep_pow_pos_up]. cbv zeta.
    destruct (hstep_pow_pos_up (p, 0%Z) e') as [m s] eqn:Er.
    try rewrite Er in IH.
    destruct IH as [Hm [Hs Hle]].
    assert (Hpe0 : (0 <= Z.pow p (Z.pos e'))%Z) by (apply Z.pow_nonneg; exact Hp).
    pose proof (hstep_mul_up_spec _ _ m s m s Hpe0 Hpe0 Hm Hs Hle Hm Hs Hle) as Hsq.
    destruct (hstep_mul_up (m, s) (m, s)) as [m2 s2] eqn:Esq.
    try rewrite Esq in Hsq.
    destruct Hsq as [Hm2 [Hs2 Hle2]].
    assert (Hsq0 : (0 <= Z.pow p (Z.pos e') * Z.pow p (Z.pos e'))%Z) by nia.
    assert (Hp1 : (p <= p * Z.pow 2 0)%Z) by (change (Z.pow 2 0) with 1%Z; lia).
    pose proof (hstep_mul_up_spec p _ p 0%Z m2 s2 Hp Hsq0 Hp ltac:(lia) Hp1 Hm2 Hs2 Hle2) as Htot.
    destruct (hstep_mul_up (p, 0%Z) (m2, s2)) as [m3 s3] eqn:Etot.
    try rewrite Etot in Htot.
    destruct Htot as [Hm3 [Hs3 Hle3]].
    split; [exact Hm3 | split; [exact Hs3 |]].
    rewrite Pos2Z.inj_xI.
    replace (2 * Z.pos e' + 1)%Z with (1 + (Z.pos e' + Z.pos e'))%Z by lia.
    rewrite !Z.pow_add_r by lia. rewrite Z.pow_1_r. exact Hle3.
  - cbn [hstep_pow_pos_up]. cbv zeta.
    destruct (hstep_pow_pos_up (p, 0%Z) e') as [m s] eqn:Er.
    try rewrite Er in IH.
    destruct IH as [Hm [Hs Hle]].
    assert (Hpe0 : (0 <= Z.pow p (Z.pos e'))%Z) by (apply Z.pow_nonneg; exact Hp).
    pose proof (hstep_mul_up_spec _ _ m s m s Hpe0 Hpe0 Hm Hs Hle Hm Hs Hle) as Hsq.
    destruct (hstep_mul_up (m, s) (m, s)) as [m2 s2] eqn:Esq.
    try rewrite Esq in Hsq.
    destruct Hsq as [Hm2 [Hs2 Hle2]].
    split; [exact Hm2 | split; [exact Hs2 |]].
    rewrite Pos2Z.inj_xO.
    replace (2 * Z.pos e')%Z with (Z.pos e' + Z.pos e')%Z by lia.
    rewrite Z.pow_add_r by lia. exact Hle2.
  - cbn [hstep_pow_pos_up].
    change (Z.pos xH) with 1%Z. rewrite Z.pow_1_r.
    change (Z.pow 2 0) with 1%Z. lia.
Defined.

Definition hstep_pow_le_pow2_b (p : Z) (e : positive) (Np : Z) : bool :=
  match hstep_pow_pos_up (p, 0%Z) e with
  | (m, s) => andb (Z.ltb 0%Z m) (Z.leb (Z.log2 m + 1 + s)%Z Np)
  end.

Lemma hstep_pow_le_pow2_sound : forall (p : Z) (e : positive) (Np : Z),
  (0 <= p)%Z ->
  hstep_pow_le_pow2_b p e Np = true ->
  (Z.pow p (Z.pos e) <= Z.pow 2 Np)%Z.
Proof.
  intros p e Np Hp Hchk.
  unfold hstep_pow_le_pow2_b in Hchk.
  pose proof (hstep_pow_pos_up_spec p e Hp) as Hspec.
  destruct (hstep_pow_pos_up (p, 0%Z) e) as [m s] eqn:Ep.
  try rewrite Ep in Hspec. try rewrite Ep in Hchk.
  destruct Hspec as [Hm [Hs Hle]].
  apply Bool.andb_true_iff in Hchk. destruct Hchk as [Hmpos Hexp].
  apply Z.ltb_lt in Hmpos. apply Z.leb_le in Hexp.
  pose proof (Z.log2_spec m Hmpos) as [_ Hmlog].
  assert (Hmlt : (m <= Z.pow 2 (Z.log2 m + 1))%Z).
  { replace (Z.log2 m + 1)%Z with (Z.succ (Z.log2 m))%Z by lia. lia. }
  assert (Hlg0 : (0 <= Z.log2 m)%Z) by apply Z.log2_nonneg.
  apply (Z.le_trans _ _ _ Hle).
  apply (Z.le_trans _ (Z.pow 2 (Z.log2 m + 1) * Z.pow 2 s)%Z).
  - pose proof (Z.pow_nonneg 2 s ltac:(lia)) as Hp2s. nia.
  - rewrite <- Z.pow_add_r by lia.
    apply Z.pow_le_mono_r; lia.
Defined.

Lemma hstep_pow2_3 : (Z.pow 3 10000 <= Z.pow 2 15850)%Z.
Proof.
  apply (hstep_pow_le_pow2_sound 3%Z 10000%positive 15850%Z ltac:(lia)).
  vm_compute. reflexivity.
Defined.

Lemma hstep_pow2_5 : (Z.pow 5 10000 <= Z.pow 2 23220)%Z.
Proof.
  apply (hstep_pow_le_pow2_sound 5%Z 10000%positive 23220%Z ltac:(lia)).
  vm_compute. reflexivity.
Defined.

Lemma hstep_pow2_7 : (Z.pow 7 10000 <= Z.pow 2 28074)%Z.
Proof.
  apply (hstep_pow_le_pow2_sound 7%Z 10000%positive 28074%Z ltac:(lia)).
  vm_compute. reflexivity.
Defined.

Lemma hstep_pow2_11 : (Z.pow 11 10000 <= Z.pow 2 34595)%Z.
Proof.
  apply (hstep_pow_le_pow2_sound 11%Z 10000%positive 34595%Z ltac:(lia)).
  vm_compute. reflexivity.
Defined.

Lemma hstep_pow2_13 : (Z.pow 13 10000 <= Z.pow 2 37005)%Z.
Proof.
  apply (hstep_pow_le_pow2_sound 13%Z 10000%positive 37005%Z ltac:(lia)).
  vm_compute. reflexivity.
Defined.

Lemma hstep_6prime_pow2 :
  (Z.pow 3 10000 <= Z.pow 2 15850 /\
   Z.pow 5 10000 <= Z.pow 2 23220 /\
   Z.pow 7 10000 <= Z.pow 2 28074 /\
   Z.pow 11 10000 <= Z.pow 2 34595 /\
   Z.pow 13 10000 <= Z.pow 2 37005)%Z.
Proof.
  split; [exact hstep_pow2_3 |
  split; [exact hstep_pow2_5 |
  split; [exact hstep_pow2_7 |
  split; [exact hstep_pow2_11 | exact hstep_pow2_13]]]].
Defined.

Lemma hstep_pow2_ge_lin : forall n : nat,
  (131072 * (Z.of_nat n + 20) <= 5 * Z.pow 2 (Z.of_nat n + 19))%Z.
Proof.
  intro n. induction n as [| n IH].
  - change (Z.of_nat 0) with 0%Z.
    change (Z.pow 2 (0 + 19))%Z with 524288%Z. lia.
  - rewrite Nat2Z.inj_succ.
    replace (Z.succ (Z.of_nat n) + 19)%Z with (Z.succ (Z.of_nat n + 19))%Z by lia.
    rewrite Z.pow_succ_r by lia. lia.
Defined.

Lemma hstep_x_log2_ratio : forall x : Z,
  (500000 <= x)%Z -> (131072 * (Z.log2 x + 1) <= 5 * x)%Z.
Proof.
  intros x Hx.
  destruct (Z.ltb x 524288%Z) eqn:Hlt.
  - apply Z.ltb_lt in Hlt.
    assert (Hlg : (Z.log2 x <= 18)%Z).
    { apply (Z.le_trans _ (Z.log2 524287%Z)).
      - apply Z.log2_le_mono. lia.
      - change (Z.log2 524287%Z) with 18%Z. lia. }
    lia.
  - apply Z.ltb_ge in Hlt.
    assert (Hlg : (19 <= Z.log2 x)%Z).
    { apply (Z.le_trans _ (Z.log2 524288%Z)).
      - change (Z.log2 524288%Z) with 19%Z. lia.
      - apply Z.log2_le_mono. lia. }
    pose proof (hstep_pow2_ge_lin (Z.to_nat (Z.log2 x - 19)%Z)) as Hlin.
    rewrite Z2Nat.id in Hlin by lia.
    replace (Z.log2 x - 19 + 20)%Z with (Z.log2 x + 1)%Z in Hlin by lia.
    replace (Z.log2 x - 19 + 19)%Z with (Z.log2 x)%Z in Hlin by lia.
    pose proof (Z.log2_spec x ltac:(lia)) as [Hsp _].
    lia.
Defined.

(* ==================== Section 5: pure power-of-two RHS upper bound ==================== *)

Definition hstep_rhs_bit_num : Z :=
  (10000 * 139608067328 + 15850 * 84098083725 + 23220 * 39896746735
   + 28074 * 23873004470 + 34595 * 20353713963 + 37005 * 6744808005)%Z.

Definition hstep_rhs_bits (z : Z) : Z :=
  (hstep_rhs_bit_num * z + 10000 * 360360 * 169132032 * (Z.log2 z + 1))%Z.

Lemma hstep_prime_scale : forall p e Np : Z,
  (0 <= p)%Z -> (0 <= e)%Z -> (0 <= Np)%Z ->
  (Z.pow p 10000 <= Z.pow 2 Np)%Z ->
  (Z.pow (Z.pow p e) 10000 <= Z.pow 2 (Np * e))%Z.
Proof.
  intros p e Np Hp He HNp Hle.
  rewrite <- Z.pow_mul_r by lia.
  replace (e * 10000)%Z with (10000 * e)%Z by lia.
  rewrite Z.pow_mul_r by lia.
  apply (Z.le_trans _ (Z.pow (Z.pow 2 Np) e)).
  - apply Z.pow_le_mono_l. split; [apply Z.pow_nonneg; lia | exact Hle].
  - rewrite <- Z.pow_mul_r by lia. apply Z.le_refl.
Defined.

Lemma hstep_pow6_pow10000_le : forall e : hstep_exp6,
  hstep_exp6_nonneg e ->
  (Z.pow (hstep_pow6 e) 10000
   <= Z.pow 2 (10000 * e6_2 e + 15850 * e6_3 e + 23220 * e6_5 e
               + 28074 * e6_7 e + 34595 * e6_11 e + 37005 * e6_13 e))%Z.
Proof.
  intros [a2 a3 a5 a7 a11 a13] [Ha2 [Ha3 [Ha5 [Ha7 [Ha11 Ha13]]]]].
  unfold hstep_pow6. cbn [e6_2 e6_3 e6_5 e6_7 e6_11 e6_13] in *.
  rewrite !Z.pow_mul_l.
  assert (H2 : (Z.pow (Z.pow 2 a2) 10000 <= Z.pow 2 (10000 * a2))%Z).
  { rewrite <- Z.pow_mul_r by (clear - Ha2; lia).
    rewrite (Z.mul_comm a2 10000%Z).
    apply Z.le_refl. }
  pose proof (hstep_prime_scale 3 a3 15850 ltac:(clear; lia) Ha3 ltac:(clear; lia) hstep_pow2_3) as H3.
  pose proof (hstep_prime_scale 5 a5 23220 ltac:(clear; lia) Ha5 ltac:(clear; lia) hstep_pow2_5) as H5.
  pose proof (hstep_prime_scale 7 a7 28074 ltac:(clear; lia) Ha7 ltac:(clear; lia) hstep_pow2_7) as H7.
  pose proof (hstep_prime_scale 11 a11 34595 ltac:(clear; lia) Ha11 ltac:(clear; lia) hstep_pow2_11) as H11.
  pose proof (hstep_prime_scale 13 a13 37005 ltac:(clear; lia) Ha13 ltac:(clear; lia) hstep_pow2_13) as H13.
  assert (Hnn2 : (0 <= Z.pow (Z.pow 2 a2) 10000)%Z) by (apply Z.pow_nonneg; apply Z.pow_nonneg; clear; lia).
  assert (Hnn3 : (0 <= Z.pow (Z.pow 3 a3) 10000)%Z) by (apply Z.pow_nonneg; apply Z.pow_nonneg; clear; lia).
  assert (Hnn5 : (0 <= Z.pow (Z.pow 5 a5) 10000)%Z) by (apply Z.pow_nonneg; apply Z.pow_nonneg; clear; lia).
  assert (Hnn7 : (0 <= Z.pow (Z.pow 7 a7) 10000)%Z) by (apply Z.pow_nonneg; apply Z.pow_nonneg; clear; lia).
  assert (Hnn11 : (0 <= Z.pow (Z.pow 11 a11) 10000)%Z) by (apply Z.pow_nonneg; apply Z.pow_nonneg; clear; lia).
  assert (Hnn13 : (0 <= Z.pow (Z.pow 13 a13) 10000)%Z) by (apply Z.pow_nonneg; apply Z.pow_nonneg; clear; lia).
  assert (Hnn23 : (0 <= Z.pow (Z.pow 2 a2) 10000 * Z.pow (Z.pow 3 a3) 10000)%Z)
    by exact (Z.mul_nonneg_nonneg _ _ Hnn2 Hnn3).
  assert (Hnn235 : (0 <= Z.pow (Z.pow 2 a2) 10000 * Z.pow (Z.pow 3 a3) 10000
                         * Z.pow (Z.pow 5 a5) 10000)%Z)
    by exact (Z.mul_nonneg_nonneg _ _ Hnn23 Hnn5).
  assert (Hnn2357 : (0 <= Z.pow (Z.pow 2 a2) 10000 * Z.pow (Z.pow 3 a3) 10000
                          * Z.pow (Z.pow 5 a5) 10000 * Z.pow (Z.pow 7 a7) 10000)%Z)
    by exact (Z.mul_nonneg_nonneg _ _ Hnn235 Hnn7).
  assert (Hnn235711 : (0 <= Z.pow (Z.pow 2 a2) 10000 * Z.pow (Z.pow 3 a3) 10000
                            * Z.pow (Z.pow 5 a5) 10000 * Z.pow (Z.pow 7 a7) 10000
                            * Z.pow (Z.pow 11 a11) 10000)%Z)
    by exact (Z.mul_nonneg_nonneg _ _ Hnn2357 Hnn11).
  assert (H23 : (Z.pow (Z.pow 2 a2) 10000 * Z.pow (Z.pow 3 a3) 10000
                 <= Z.pow 2 (10000 * a2) * Z.pow 2 (15850 * a3))%Z)
    by exact (Z.mul_le_mono_nonneg _ _ _ _ Hnn2 H2 Hnn3 H3).
  assert (H235 : (Z.pow (Z.pow 2 a2) 10000 * Z.pow (Z.pow 3 a3) 10000
                  * Z.pow (Z.pow 5 a5) 10000
                  <= Z.pow 2 (10000 * a2) * Z.pow 2 (15850 * a3)
                     * Z.pow 2 (23220 * a5))%Z)
    by exact (Z.mul_le_mono_nonneg _ _ _ _ Hnn23 H23 Hnn5 H5).
  assert (H2357 : (Z.pow (Z.pow 2 a2) 10000 * Z.pow (Z.pow 3 a3) 10000
                   * Z.pow (Z.pow 5 a5) 10000 * Z.pow (Z.pow 7 a7) 10000
                   <= Z.pow 2 (10000 * a2) * Z.pow 2 (15850 * a3)
                      * Z.pow 2 (23220 * a5) * Z.pow 2 (28074 * a7))%Z)
    by exact (Z.mul_le_mono_nonneg _ _ _ _ Hnn235 H235 Hnn7 H7).
  assert (H235711 : (Z.pow (Z.pow 2 a2) 10000 * Z.pow (Z.pow 3 a3) 10000
                     * Z.pow (Z.pow 5 a5) 10000 * Z.pow (Z.pow 7 a7) 10000
                     * Z.pow (Z.pow 11 a11) 10000
                     <= Z.pow 2 (10000 * a2) * Z.pow 2 (15850 * a3)
                        * Z.pow 2 (23220 * a5) * Z.pow 2 (28074 * a7)
                        * Z.pow 2 (34595 * a11))%Z)
    by exact (Z.mul_le_mono_nonneg _ _ _ _ Hnn2357 H2357 Hnn11 H11).
  assert (Hall : (Z.pow (Z.pow 2 a2) 10000 * Z.pow (Z.pow 3 a3) 10000
                  * Z.pow (Z.pow 5 a5) 10000 * Z.pow (Z.pow 7 a7) 10000
                  * Z.pow (Z.pow 11 a11) 10000 * Z.pow (Z.pow 13 a13) 10000
                  <= Z.pow 2 (10000 * a2) * Z.pow 2 (15850 * a3)
                     * Z.pow 2 (23220 * a5) * Z.pow 2 (28074 * a7)
                     * Z.pow 2 (34595 * a11) * Z.pow 2 (37005 * a13))%Z)
    by exact (Z.mul_le_mono_nonneg _ _ _ _ Hnn235711 H235711 Hnn13 H13).
  rewrite <- !Z.pow_add_r in Hall by (clear - Ha2 Ha3 Ha5 Ha7 Ha11 Ha13; lia).
  exact Hall.
Defined.

Lemma hstep_13smooth_base_pow10000 :
  (Z.pow hstep_13smooth_base 10000 <= Z.pow 2 hstep_rhs_bit_num)%Z.
Proof.
  rewrite hstep_13smooth_base_def.
  assert (HDnn : hstep_exp6_nonneg hstep_exp6_Dval)
    by (unfold hstep_exp6_nonneg, hstep_exp6_Dval; cbn; lia).
  pose proof (hstep_pow6_pow10000_le hstep_exp6_Dval HDnn) as Hle.
  assert (Hnum :
    (10000 * e6_2 hstep_exp6_Dval + 15850 * e6_3 hstep_exp6_Dval
     + 23220 * e6_5 hstep_exp6_Dval + 28074 * e6_7 hstep_exp6_Dval
     + 34595 * e6_11 hstep_exp6_Dval + 37005 * e6_13 hstep_exp6_Dval
     = hstep_rhs_bit_num)%Z)
    by (vm_compute; reflexivity).
  rewrite Hnum in Hle. exact Hle.
Defined.

Theorem hstep_rhs_pow2 : forall x : nat,
  (500000 <= x)%nat ->
  (Z.pow (Z.of_nat (rsTL_prod (map Lambda (seq (S (x / 60)) (x - x / 60)))))
         (1000000 * 360360 * 10000)
   <= Z.pow 2 (hstep_rhs_bits (Z.of_nat x)))%Z.
Proof.
  intros x Hx5.
  pose proof (proj1 (Nat2Z.inj_le 500000 x) Hx5) as HxZ.
  rewrite hstep_Z_of_nat_500000 in HxZ.
  pose proof (hstep_Z_master_mult x Hx5) as Hmast.
  set (R := Z.of_nat (rsTL_prod (map Lambda (seq (S (x / 60)) (x - x / 60))))) in *.
  assert (HR0 : (0 <= R)%Z) by (unfold R; apply Nat2Z.is_nonneg).
  assert (Hpow : (Z.pow (Z.pow R (1000000 * 360360)) 10000
                  <= Z.pow (Z.pow hstep_13smooth_base (Z.of_nat x)
                            * Z.pow (Z.of_nat x) (360360 * 169132032)) 10000)%Z).
  { apply Z.pow_le_mono_l. split; [apply Z.pow_nonneg; exact HR0 | exact Hmast]. }
  rewrite <- Z.pow_mul_r in Hpow by (clear; lia).
  rewrite Z.pow_mul_l in Hpow.
  assert (Hbase_nn : (0 <= hstep_13smooth_base)%Z).
  { rewrite hstep_13smooth_base_def.
    apply Z.lt_le_incl.
    apply hstep_pow6_pos.
    unfold hstep_exp6_nonneg, hstep_exp6_Dval. cbn. clear. lia. }
  assert (HF1 : (Z.pow (Z.pow hstep_13smooth_base (Z.of_nat x)) 10000
                 <= Z.pow 2 (hstep_rhs_bit_num * Z.of_nat x))%Z).
  { rewrite <- Z.pow_mul_r by (clear - x; lia).
    rewrite (Z.mul_comm (Z.of_nat x) 10000%Z).
    rewrite Z.pow_mul_r by (clear - x; lia).
    apply (Z.le_trans _ (Z.pow (Z.pow 2 hstep_rhs_bit_num) (Z.of_nat x))).
    - apply Z.pow_le_mono_l.
      split; [apply Z.pow_nonneg; exact Hbase_nn | exact hstep_13smooth_base_pow10000].
    - rewrite <- Z.pow_mul_r by (clear - x; unfold hstep_rhs_bit_num; lia).
      apply Z.le_refl. }
  assert (Hxlog : (Z.of_nat x <= Z.pow 2 (Z.log2 (Z.of_nat x) + 1))%Z).
  { pose proof (Z.log2_spec (Z.of_nat x) ltac:(clear - HxZ; lia)) as [_ Hhi].
    replace (Z.log2 (Z.of_nat x) + 1)%Z with (Z.succ (Z.log2 (Z.of_nat x)))%Z
      by (clear - x; lia).
    apply Z.lt_le_incl. exact Hhi. }
  assert (Hlg0 : (0 <= Z.log2 (Z.of_nat x))%Z) by (apply Z.log2_nonneg).
  assert (HF2 : (Z.pow (Z.pow (Z.of_nat x) (360360 * 169132032)) 10000
                 <= Z.pow 2 (10000 * 360360 * 169132032 * (Z.log2 (Z.of_nat x) + 1)))%Z).
  { rewrite <- Z.pow_mul_r by (clear; lia).
    apply (Z.le_trans _ (Z.pow (Z.pow 2 (Z.log2 (Z.of_nat x) + 1)) (360360 * 169132032 * 10000))).
    - apply Z.pow_le_mono_l. split; [apply Nat2Z.is_nonneg | exact Hxlog].
    - rewrite <- Z.pow_mul_r by (clear - Hlg0; lia).
      replace ((Z.log2 (Z.of_nat x) + 1) * (360360 * 169132032 * 10000))%Z
        with (10000 * 360360 * 169132032 * (Z.log2 (Z.of_nat x) + 1))%Z
        by (clear - x; lia).
      apply Z.le_refl. }
  apply (Z.le_trans _ _ _ Hpow).
  unfold hstep_rhs_bits.
  rewrite Z.pow_add_r by (clear - Hlg0; unfold hstep_rhs_bit_num; lia).
  apply Z.mul_le_mono_nonneg.
  - apply Z.pow_nonneg. apply Z.pow_nonneg. exact Hbase_nn.
  - exact HF1.
  - apply Z.pow_nonneg. apply Z.pow_nonneg. apply Nat2Z.is_nonneg.
  - exact HF2.
Defined.

(* ==================== Section 6: assumption audit ==================== *)

Print Assumptions hstep_wtu_balance.
Print Assumptions hstep_wtuEp_eq_Em.
Print Assumptions hstep_wtu_no_rho.
Print Assumptions hstep_Z_master_mult.
Print Assumptions hstep_6prime_pow2.
Print Assumptions hstep_x_log2_ratio.
Print Assumptions hstep_rhs_pow2.
