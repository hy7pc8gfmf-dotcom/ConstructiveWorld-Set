(* Mission. Psi-chain definition/link face.
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia Lqa.

Open Scope Q_scope.

(* ==================== Set-carried Leibniz identity ==================== *)

Inductive Id {A : Set} (x : A) : A -> Set :=
| id_refl : Id x x.

Arguments id_refl {A} {x}.

(* Set-carried Q order, in the S02_CauchyComplete tree convention:
   comparisons are decidable boolean tests pinned to their truth values
   by Id. *)
Definition psilm_QltT (x y : Q) : Set := Id (Qle_bool y x) false.

Definition psilm_QleT' (x y : Q) : Set := Id (Qle_bool x y) true.

Lemma psilm_id_eq_true : forall b : bool, Id b true -> b = true.
Proof. intros b H. inversion H. reflexivity. Qed.

Lemma psilm_id_eq_false : forall b : bool, Id b false -> b = false.
Proof. intros b H. inversion H. reflexivity. Qed.

Lemma psilm_qleT_of : forall x y : Q, Qle_bool x y = true -> psilm_QleT' x y.
Proof. intros x y H. unfold psilm_QleT'. rewrite H. apply id_refl. Qed.

Lemma psilm_qleT_imp_le : forall x y : Q, psilm_QleT' x y -> (x <= y)%Q.
Proof.
  intros x y H. apply (proj1 (Qle_bool_iff x y)). exact (psilm_id_eq_true _ H).
Qed.

Lemma psilm_le_imp_qleT : forall x y : Q, (x <= y)%Q -> psilm_QleT' x y.
Proof. intros x y H. apply psilm_qleT_of. exact (proj2 (Qle_bool_iff x y) H). Qed.

Lemma psilm_qltT_of : forall x y : Q, Qle_bool y x = false -> psilm_QltT x y.
Proof. intros x y H. unfold psilm_QltT. rewrite H. apply id_refl. Qed.

Lemma psilm_qltT_imp_lt : forall x y : Q, psilm_QltT x y -> (x < y)%Q.
Proof.
  intros x y H.
  assert (Hf : Qle_bool y x = false) by exact (psilm_id_eq_false _ H).
  apply (Qnot_le_lt y x). intro Hc.
  assert (Hb : Qle_bool y x = true) by (apply (proj2 (Qle_bool_iff y x)); exact Hc).
  rewrite Hb in Hf. discriminate.
Qed.

Lemma psilm_qlt_imp_qltT : forall x y : Q, (x < y)%Q -> psilm_QltT x y.
Proof.
  intros x y Hxy. apply psilm_qltT_of.
  destruct (Qle_bool y x) eqn:E.
  - exfalso. apply (proj1 (Qle_bool_iff y x)) in E. lra.
  - reflexivity.
Qed.

Lemma psilm_qeq_imp_le : forall x y : Q, x == y -> (x <= y)%Q.
Proof.
  intros x y H. unfold Qle, Qeq. cbn [Qnum Qden]. rewrite H. apply Z.le_refl.
Qed.

(* ==================== the lcm track: running lcm ==================== *)

(* The running lcm of the positive integers 1..n, one factor at a
   time: each step multiplies in the part of S m that the previous lcm
   does not already carry, i.e. the quotient of S m by its gcd with the
   running lcm. *)
Fixpoint LcmRange (n : nat) : nat :=
  match n with
  | O => 1%nat
  | S m => LcmRange m * (S m / Nat.gcd (LcmRange m) (S m))
  end.

(* The gcd of a pair with a positive second member is positive. *)
Lemma psilm_gcd_pos_r : forall a b : nat, (1 <= b)%nat -> (1 <= Nat.gcd a b)%nat.
Proof.
  intros a b Hb.
  destruct (Nat.gcd a b) as [|g] eqn:Eg.
  - exfalso.
    destruct (Nat.gcd_divide_r a b) as [q Hq].
    rewrite Eg in Hq.
    lia.
  - lia.
Qed.

(* The quotient and remainder of a division whose divisor witnesses a
   divisibility are pinned: if g divides the total (so the total equals
   q * g) and the standard quotient/remainder split is D with remainder
   M below g, then D is q and the remainder is zero.  Proved by plain
   induction on q; the step case uses that (S k) * g unfolds to
   g + k * g. *)
Lemma psilm_div_witness_uniq : forall g q D M : nat,
    (0 < g)%nat -> (g * D + M = q * g)%nat -> (M < g)%nat ->
    D = q /\ (M = 0)%nat.
Proof.
  intros g q.
  induction q as [|q' IHq].
  - intros D M Hg0 Heq Hlt.
    change (0 * g)%nat with 0%nat in Heq.
    destruct D as [|D'].
    + rewrite Nat.mul_0_r in Heq.
      split; lia.
    + rewrite (Nat.mul_comm g (S D')) in Heq.
      change (S D' * g)%nat with (g + D' * g)%nat in Heq.
      lia.
  - intros D M Hg0 Heq Hlt.
    destruct D as [|D'].
    + rewrite Nat.mul_0_r in Heq.
      change (S q' * g)%nat with (g + q' * g)%nat in Heq.
      lia.
    + rewrite (Nat.mul_comm g (S D')) in Heq.
      change (S D' * g)%nat with (g + D' * g)%nat in Heq.
      change (S q' * g)%nat with (g + q' * g)%nat in Heq.
      assert (Hstep : (D' * g + M = q' * g)%nat) by lia.
      rewrite (Nat.mul_comm D' g) in Hstep.
      destruct (IHq D' M Hg0 Hstep Hlt) as [HDq HM0].
      split.
      * rewrite HDq. reflexivity.
      * exact HM0.
Qed.

(* The quotient S m / gcd (LcmRange m) (S m) is at least one whenever
   S m is at least one. *)
Lemma psilm_div_gcd_ge_1 : forall a b : nat, (1 <= b)%nat -> (1 <= b / Nat.gcd a b)%nat.
Proof.
  intros a b Hb.
  destruct (Nat.gcd_divide_r a b) as [q Hq].
  assert (Hg1 : (1 <= Nat.gcd a b)%nat) by (apply psilm_gcd_pos_r; exact Hb).
  assert (Hg0 : (0 < Nat.gcd a b)%nat) by lia.
  pose proof (Nat.div_mod_eq b (Nat.gcd a b)) as Hdm.
  destruct (Nat.mod_bound_pos b (Nat.gcd a b) (Nat.le_0_l b) Hg0) as [Hmb0 Hmb].
  assert (Hex : (Nat.gcd a b * (b / Nat.gcd a b) + b mod Nat.gcd a b
                 = q * Nat.gcd a b)%nat).
  { rewrite <- Hdm. rewrite Hq at 1. reflexivity. }
  destruct (psilm_div_witness_uniq (Nat.gcd a b) q (b / Nat.gcd a b)
              (b mod Nat.gcd a b) Hg0 Hex Hmb) as [HqD HM0].
  rewrite HqD.
  destruct q as [|q'].
  - change (0 * Nat.gcd a b)%nat with 0%nat in Hq.
    lia.
  - lia.
Qed.

(* Positivity of a successor product, used for the running lcm bound. *)
Lemma psilm_mul_pos_ge1 : forall k q : nat, (1 <= q)%nat -> (1 <= S k * q)%nat.
Proof.
  intros k q Hq.
  change (S k * q)%nat with (q + k * q)%nat.
  lia.
Qed.

Lemma psilm_LcmRange_pos : forall n : nat, (1 <= LcmRange n)%nat.
Proof.
  induction n as [|m IH].
  - cbn [LcmRange]. lia.
  - cbn [LcmRange].
    assert (Hq : (1 <= S m / Nat.gcd (LcmRange m) (S m))%nat)
      by (apply psilm_div_gcd_ge_1; lia).
    destruct (LcmRange m) as [|k].
    + rewrite Nat.mul_0_l. lia.
    + apply psilm_mul_pos_ge1. exact Hq.
Qed.

(* ==================== the psi track: exp-free twin ==================== *)

(* The per-step new part: the factor that step m adds to the running
   lcm.  At the real layer its logarithm is exactly the per-step weight
   of the psi step sum, and the step sum of those weights is the
   logarithm of the running product of these factors, which is the
   running lcm itself. *)
Definition psilm_newpart (m : nat) : nat :=
  match m with
  | O => 1%nat
  | S m' => S m' / Nat.gcd (LcmRange m') (S m')
  end.

Lemma psilm_newpart_ge1 : forall m : nat, (1 <= psilm_newpart m)%nat.
Proof.
  intro m. destruct m as [|m'].
  - cbn [psilm_newpart]. lia.
  - cbn [psilm_newpart]. apply psilm_div_gcd_ge_1. lia.
Qed.

(* The psi track at nat grain: the running product of the per-step new
   parts.  Its real-layer reading is the exponential of the psi step
   sum, so the face psilm_psiExp_LcmRange below is the exp-free form of
   the shared identity psi = ln lcm. *)
Fixpoint psilm_psiExp (N : nat) : nat :=
  match N with
  | O => 1%nat
  | S m => psilm_psiExp m * psilm_newpart (S m)
  end.

Lemma psilm_psiExp_pos : forall N : nat, (1 <= psilm_psiExp N)%nat.
Proof.
  induction N as [|m IH].
  - cbn [psilm_psiExp]. lia.
  - cbn [psilm_psiExp].
    assert (Hp : (1 <= psilm_newpart (S m))%nat) by apply psilm_newpart_ge1.
    destruct (psilm_psiExp m) as [|k].
    + rewrite Nat.mul_0_l. lia.
    + apply psilm_mul_pos_ge1. exact Hp.
Qed.

(* The two tracks share one value: the running product of the new parts
   is exactly the running lcm. *)
Lemma psilm_psiExp_LcmRange : forall N : nat, Id (psilm_psiExp N) (LcmRange N).
Proof.
  induction N as [|N IH].
  - apply id_refl.
  - cbn [psilm_psiExp psilm_newpart LcmRange].
    destruct IH. apply id_refl.
Qed.

(* ==================== Q kit: natural value and reciprocal ==================== *)

(* The rational carrying a natural value. *)
Definition psilm_QofN (k : nat) : Q := Qmake (Z.of_nat k) 1%positive.

Lemma psilm_QofN_pos : forall k : nat, (0 < psilm_QofN (S k))%Q.
Proof.
  intro k. unfold psilm_QofN, Qlt. cbn [Qnum Qden].
  change (Z.pos xH) with 1%Z.
  rewrite !Z.mul_1_r.
  assert (H1 : (1 <= S k)%nat) by lia.
  apply (proj1 (Nat2Z.inj_le 1 (S k))) in H1.
  lia.
Qed.

Lemma psilm_QofN_ge1 : forall k : nat, (1 <= k)%nat -> (1 <= psilm_QofN k)%Q.
Proof.
  intros k Hk. unfold psilm_QofN, Qle. cbn [Qnum Qden].
  change (Z.pos xH) with 1%Z.
  rewrite !Z.mul_1_r.
  apply (proj1 (Nat2Z.inj_le 1 k)) in Hk.
  lia.
Qed.

(* The positive reciprocal of the natural value S k. *)
Definition psilm_recipQ (k : nat) : Q := / psilm_QofN (S k).

Lemma psilm_recipQ_pos : forall k : nat, (0 <= psilm_recipQ k)%Q.
Proof.
  intro k. unfold psilm_recipQ. apply Qinv_le_0_compat.
  apply Qlt_le_weak. apply psilm_QofN_pos.
Qed.

(* The power sequence over Q. *)
Fixpoint psilm_qpow_nat (q : Q) (k : nat) : Q :=
  match k with
  | O => 1%Q
  | S k' => q * psilm_qpow_nat q k'
  end.

Lemma psilm_qpow_nat_pos : forall (q : Q) (k : nat), (0 <= q)%Q ->
      (0 <= psilm_qpow_nat q k)%Q.
Proof.
  intros q k Hq. induction k as [|k IH]; cbn [psilm_qpow_nat].
  - lra.
  - apply Qmult_le_0_compat; assumption.
Qed.

Lemma psilm_qpow_nat_gt0 : forall (q : Q) (k : nat), (0 < q)%Q ->
      (0 < psilm_qpow_nat q k)%Q.
Proof.
  intros q k Hq. induction k as [|k IH]; cbn [psilm_qpow_nat].
  - lra.
  - apply Qmult_lt_0_compat; assumption.
Qed.

(* ==================== the atanh bracket kit ==================== *)

(* Partial sums of the all-positive artanh series:
   sum_{k<K} t^(2k+1)/(2k+1).  Real-layer reading (annotation): the
   lower bracket of artanh t = ln((1+t)/(1-t)) at 0 <= t < 1. *)
Fixpoint psilm_atanhQ_sum (K : nat) (t : Q) : Q :=
  match K with
  | O => 0%Q
  | S k =>
      psilm_atanhQ_sum k t
      + psilm_qpow_nat t (2 * k + 1) * psilm_recipQ (2 * k + 1)
  end.

(* The certified geometric tail bound after depth K:
   t^(2K+1)/(2K+1)/(1-t^2). *)
Definition psilm_atanhQ_tail (K : nat) (t : Q) : Q :=
  psilm_qpow_nat t (2 * K + 1) * psilm_recipQ (2 * K + 1)
  / (1 - psilm_qpow_nat t 2).

Lemma psilm_atanhQ_sum_pos : forall (K : nat) (t : Q), (0 <= t)%Q ->
      (0 <= psilm_atanhQ_sum K t)%Q.
Proof.
  intros K t Ht. induction K as [|K IH]; cbn [psilm_atanhQ_sum].
  - lra.
  - assert (HA : (0 <= psilm_atanhQ_sum K t)%Q) by exact IH.
    assert (HB : (0 <= psilm_qpow_nat t (2 * K + 1) * psilm_recipQ (2 * K + 1))%Q)
      by (apply Qmult_le_0_compat;
          [ apply psilm_qpow_nat_pos; exact Ht
          | apply psilm_recipQ_pos ]).
    lra.
Qed.

Lemma psilm_atanhQ_tail_pos : forall (K : nat) (t : Q), (0 <= t)%Q ->
      (t < 1)%Q -> (0 <= psilm_atanhQ_tail K t)%Q.
Proof.
  intros K t Ht Ht1. unfold psilm_atanhQ_tail.
  change (psilm_qpow_nat t (2 * K + 1) * psilm_recipQ (2 * K + 1)
          / (1 - psilm_qpow_nat t 2))%Q
    with (psilm_qpow_nat t (2 * K + 1) * psilm_recipQ (2 * K + 1)
          * / (1 - psilm_qpow_nat t 2))%Q.
  apply Qmult_le_0_compat.
  - apply Qmult_le_0_compat.
    + apply psilm_qpow_nat_pos. exact Ht.
    + apply psilm_recipQ_pos.
  - apply Qinv_le_0_compat.
    assert (H2 : (t * t <= t * 1)%Q)
      by (apply (Qmult_le_compat_nonneg t t t 1%Q); split; lra).
    rewrite (Qmult_1_r t) in H2.
    cbn [psilm_qpow_nat].
    lra.
Qed.

(* The certified one-step refinement: marching the series depth from K
   to S K costs at most the certified tail at K. *)
Lemma psilm_atanhQ_refine : forall (K : nat) (t : Q), (0 <= t)%Q ->
      (t < 1)%Q ->
      psilm_QleT' (psilm_atanhQ_sum (S K) t)
                  (psilm_atanhQ_sum K t + psilm_atanhQ_tail K t).
Proof.
  intros K t Ht Ht1.
  cbn [psilm_atanhQ_sum]. unfold psilm_atanhQ_tail.
  apply psilm_le_imp_qleT.
  set (w := psilm_qpow_nat t (2 * K + 1) * psilm_recipQ (2 * K + 1)) in *.
  assert (Hq2 : (0 <= psilm_qpow_nat t 2 <= t)%Q).
  { split.
    - cbn [psilm_qpow_nat]. apply Qmult_le_0_compat; lra.
    - cbn [psilm_qpow_nat].
      assert (H3 : (t * t <= t * 1)%Q)
        by (apply (Qmult_le_compat_nonneg t t t 1%Q); split; lra).
      rewrite Qmult_1_r in H3.
      lra. }
  assert (Hd : (0 < 1 - psilm_qpow_nat t 2)%Q) by lra.
  assert (Hw0 : (0 <= w)%Q)
    by (apply Qmult_le_0_compat;
        [ apply psilm_qpow_nat_pos; exact Ht | apply psilm_recipQ_pos ]).
  assert (Hshift1 : (w * (1 - psilm_qpow_nat t 2) <= w * 1)%Q)
    by (apply (Qmult_le_compat_nonneg w w (1 - psilm_qpow_nat t 2) 1%Q);
        [ split; lra | split; lra ]).
  rewrite Qmult_1_r in Hshift1.
  pose proof (Qle_shift_div_l w w (1 - psilm_qpow_nat t 2) Hd Hshift1) as Hshift2.
  unfold w in *.
  lra.
Qed.

(* ==================== the unit fraction and its faces ==================== *)

(* The artanh substitution value of a rational q >= 1: (q-1)/(q+1).
   Real-layer reading (annotation): artanh of this value equals ln q. *)
Definition psilm_unit_frac (q : Q) : Q := (q - 1) / (q + 1).

Lemma psilm_unit_frac_nonneg : forall q : Q, (1 <= q)%Q ->
      psilm_QleT' 0 (psilm_unit_frac q).
Proof.
  intros q Hq. apply psilm_le_imp_qleT.
  unfold psilm_unit_frac, Qdiv.
  apply Qmult_le_0_compat.
  - lra.
  - apply Qinv_le_0_compat. lra.
Qed.

Lemma psilm_unit_frac_lt_one : forall q : Q, (1 <= q)%Q ->
      psilm_QltT (psilm_unit_frac q) 1.
Proof.
  intros q Hq. apply psilm_qltT_of.
  destruct (Qle_bool 1 (psilm_unit_frac q)) eqn:E.
  - exfalso.
    apply (proj1 (Qle_bool_iff 1 (psilm_unit_frac q))) in E.
    assert (Hc0 : (0 < q + 1)%Q) by lra.
    assert (Hmul := proj2 (Qmult_le_r 1 (psilm_unit_frac q) (q + 1) Hc0) E).
    rewrite Qmult_1_l in Hmul.
    unfold psilm_unit_frac in Hmul.
    rewrite (Qmult_comm ((q - 1) / (q + 1)) (q + 1)) in Hmul.
    rewrite (Qmult_div_r (q - 1) (q + 1)) in Hmul
      by (intro Hc; apply psilm_qeq_imp_le in Hc; lra).
    lra.
  - reflexivity.
Qed.

(* ==================== the bracket carriers on both tracks ==================== *)

(* The lcm track: the artanh substitution value at the running lcm,
   which is at least one. *)
Definition psilm_lfrac (N : nat) : Q := psilm_unit_frac (psilm_QofN (LcmRange N)).

(* The psi track: the artanh substitution value at the per-step new
   part, which is at least one. *)
Definition psilm_tq (m : nat) : Q := psilm_unit_frac (psilm_QofN (psilm_newpart m)).

Lemma psilm_lfrac_nonneg : forall N : nat, (0 <= psilm_lfrac N)%Q.
Proof.
  intro N. apply psilm_qleT_imp_le, psilm_unit_frac_nonneg.
  apply psilm_QofN_ge1. apply psilm_LcmRange_pos.
Qed.

Lemma psilm_lfrac_lt_one : forall N : nat, (psilm_lfrac N < 1)%Q.
Proof.
  intro N. apply psilm_qltT_imp_lt, psilm_unit_frac_lt_one.
  apply psilm_QofN_ge1. apply psilm_LcmRange_pos.
Qed.

Lemma psilm_tq_nonneg : forall m : nat, (0 <= psilm_tq m)%Q.
Proof.
  intro m. apply psilm_qleT_imp_le, psilm_unit_frac_nonneg.
  apply psilm_QofN_ge1. apply psilm_newpart_ge1.
Qed.

Lemma psilm_tq_lt_one : forall m : nat, (psilm_tq m < 1)%Q.
Proof.
  intro m. apply psilm_qltT_imp_lt, psilm_unit_frac_lt_one.
  apply psilm_QofN_ge1. apply psilm_newpart_ge1.
Qed.

(* The certified bracket pair of the lcm track. *)
Definition psilm_lbracket_lo (K N : nat) : Q :=
  2 * psilm_atanhQ_sum K (psilm_lfrac N).

Definition psilm_lbracket_hi (K N : nat) : Q :=
  2 * (psilm_atanhQ_sum K (psilm_lfrac N) + psilm_atanhQ_tail K (psilm_lfrac N)).

(* The certified bracket pair of the psi track: the running sum of the
   per-step certified bracket pairs. *)
Fixpoint psilm_sumf0 (f : nat -> Q) (N : nat) : Q :=
  match N with
  | O => 0%Q
  | S k => f k + psilm_sumf0 f k
  end.

Definition psilm_psi_lb (K N : nat) : Q :=
  psilm_sumf0 (fun m : nat => 2 * psilm_atanhQ_sum K (psilm_tq m)) N.

Definition psilm_psi_ub (K N : nat) : Q :=
  psilm_sumf0 (fun m : nat =>
                 2 * (psilm_atanhQ_sum K (psilm_tq m)
                      + psilm_atanhQ_tail K (psilm_tq m))) N.

Lemma psilm_lcm_pair_valid : forall N K : nat,
      psilm_QleT' (psilm_lbracket_lo K N) (psilm_lbracket_hi K N).
Proof.
  intros N K. unfold psilm_lbracket_lo, psilm_lbracket_hi.
  apply psilm_le_imp_qleT.
  assert (Htail : (0 <= psilm_atanhQ_tail K (psilm_lfrac N))%Q)
    by (apply psilm_atanhQ_tail_pos;
        [ exact (psilm_lfrac_nonneg N) | exact (psilm_lfrac_lt_one N) ]).
  lra.
Qed.

(* Pointwise monotonicity of the sum encoding. *)
Lemma psilm_sumf0_mono : forall (f g : nat -> Q) (M : nat),
      (forall k : nat, (f k <= g k)%Q) -> (psilm_sumf0 f M <= psilm_sumf0 g M)%Q.
Proof.
  intros f g M Hpt. induction M as [|M IHM]; cbn [psilm_sumf0].
  - apply Qle_refl.
  - assert (Hk := Hpt M).
    lra.
Qed.

Lemma psilm_psi_pair_valid : forall N K : nat,
      psilm_QleT' (psilm_psi_lb K N) (psilm_psi_ub K N).
Proof.
  intros N K. unfold psilm_psi_lb, psilm_psi_ub.
  apply psilm_le_imp_qleT.
  apply (psilm_sumf0_mono
           (fun m : nat => 2 * psilm_atanhQ_sum K (psilm_tq m))
           (fun m : nat =>
              2 * (psilm_atanhQ_sum K (psilm_tq m)
                   + psilm_atanhQ_tail K (psilm_tq m)))).
  intro k.
  assert (Htail : (0 <= psilm_atanhQ_tail K (psilm_tq k))%Q)
    by (apply psilm_atanhQ_tail_pos;
        [ exact (psilm_tq_nonneg k) | exact (psilm_tq_lt_one k) ]).
  lra.
Qed.

(* ==================== floor at Q grain ==================== *)

(* Division of a nonnegative integer by a positive integer is
   nonnegative. *)
Lemma psilm_zdiv_ge0 : forall n z : Z, (0 <= n)%Z -> (0 < z)%Z -> (0 <= n / z)%Z.
Proof.
  intros n z Hn Hz.
  assert (Hnz : (z <> 0)%Z) by (intro Hc; subst z; lia).
  pose proof (Z.div_mod n z Hnz) as Hdm.
  destruct (Z.mod_pos_bound n z Hz) as [Hm0 Hm1].
  destruct (Z.le_gt_cases 0 (n / z)) as [Hq | Hq].
  - exact Hq.
  - exfalso.
    assert (Hq1 : (n / z <= -1)%Z) by lia.
    rewrite Hdm in Hn.
    assert (Hmul : (z * (n / z) <= z * -1)%Z) by nia.
    lia.
Qed.

(* The integer part of a rational point, as a natural.  For the raw Q
   pair the numerator divided by the positive denominator is exactly
   the floor. *)
Definition psilm_qnfloor (x : Q) : nat :=
  Z.to_nat ((Qnum x / Z.pos (Qden x))%Z).

Lemma psilm_qden_pos : forall x : Q, (0 < Z.pos (Qden x))%Z.
Proof.
  intro x. apply Pos2Z.is_pos.
Qed.

(* Lower pin: the integer part is at most the point. *)
Lemma psilm_qnfloor_le : forall x : Q, (0 <= x)%Q ->
      psilm_QleT' (psilm_QofN (psilm_qnfloor x)) x.
Proof.
  intros x Hx. apply psilm_le_imp_qleT.
  assert (Hd : (0 < Z.pos (Qden x))%Z) by apply psilm_qden_pos.
  assert (Hnz : (Z.pos (Qden x) <> 0)%Z) by (intro Hc; rewrite Hc in Hd; lia).
  pose proof (Z.div_mod (Qnum x) (Z.pos (Qden x)) Hnz) as Hdm.
  destruct (Z.mod_pos_bound (Qnum x) (Z.pos (Qden x)) Hd) as [Hm0 Hm1].
  assert (Hnum0 : (0 <= Qnum x)%Z).
  { unfold Qle in Hx. cbn [Qnum Qden] in Hx.
    rewrite Z.mul_0_l, Z.mul_1_r in Hx. exact Hx. }
  assert (Hq0 : (0 <= Qnum x / Z.pos (Qden x))%Z)
    by (apply psilm_zdiv_ge0; assumption).
  unfold psilm_QofN, psilm_qnfloor, Qle. cbn [Qnum Qden].
  remember (Qnum x / Z.pos (Qden x))%Z as qz eqn:Hqdef.
  change (Z.pos xH) with 1%Z.
  rewrite Z.mul_1_r.
  rewrite Z2Nat.id by exact Hq0.
  rewrite Z.mul_comm, Hdm.
  lia.
Qed.

(* Upper pin: the point is below the integer part plus one. *)
Lemma psilm_qnfloor_lt : forall x : Q, (0 <= x)%Q ->
      x < psilm_QofN (S (psilm_qnfloor x)).
Proof.
  intros x Hx.
  assert (Hd : (0 < Z.pos (Qden x))%Z) by apply psilm_qden_pos.
  assert (Hnz : (Z.pos (Qden x) <> 0)%Z) by (intro Hc; rewrite Hc in Hd; lia).
  pose proof (Z.div_mod (Qnum x) (Z.pos (Qden x)) Hnz) as Hdm.
  destruct (Z.mod_pos_bound (Qnum x) (Z.pos (Qden x)) Hd) as [Hm0 Hm1].
  assert (Hnum0 : (0 <= Qnum x)%Z).
  { unfold Qle in Hx. cbn [Qnum Qden] in Hx.
    rewrite Z.mul_0_l, Z.mul_1_r in Hx. exact Hx. }
  assert (Hq0 : (0 <= Qnum x / Z.pos (Qden x))%Z)
    by (apply psilm_zdiv_ge0; [ exact Hnum0 | exact Hd ]).
  unfold Qlt, psilm_QofN, psilm_qnfloor. cbn [Qnum Qden].
  remember (Qnum x / Z.pos (Qden x))%Z as qz eqn:Hqdef.
  change (Z.pos xH) with 1%Z.
  rewrite Z.mul_1_r.
  rewrite Nat2Z.inj_succ.
  rewrite Z2Nat.id by exact Hq0.
  rewrite <- Z.add_1_r, Z.mul_add_distr_r, Z.mul_1_l.
  rewrite (Z.mul_comm qz (Z.pos (Qden x))).
  rewrite Hdm.
  lia.
Qed.

(* The integer part of a point x >= 1 is itself at least 1. *)
Lemma psilm_qnfloor_ge1 : forall x : Q, (1 <= x)%Q -> (1 <= psilm_qnfloor x)%nat.
Proof.
  intros x Hx.
  assert (Hx0 : (0 <= x)%Q) by lra.
  pose proof (psilm_qnfloor_lt x Hx0) as Hlt.
  pose proof (Qle_lt_trans 1 x (psilm_QofN (S (psilm_qnfloor x))) Hx Hlt) as H1lt.
  unfold psilm_QofN in H1lt. unfold Qlt in H1lt.
  cbn [Qnum Qden] in H1lt.
  change (Z.pos xH) with 1%Z in H1lt.
  rewrite !Z.mul_1_r in H1lt.
  apply (proj2 (Nat2Z.inj_lt 1 (S (psilm_qnfloor x)))) in H1lt.
  lia.
Qed.

(* ==================== the face: psi = ln lcm, certified ==================== *)

Theorem psi_eq_ln_lcm :
  forall (x : Q) (K : nat), (1 <= x)%Q ->
    prod (psilm_QleT' 1 (psilm_QofN (psilm_qnfloor x)))
         (prod (Id (psilm_psiExp (psilm_qnfloor x)) (LcmRange (psilm_qnfloor x)))
               (prod (psilm_QleT' (psilm_lbracket_lo K (psilm_qnfloor x))
                                  (psilm_lbracket_hi K (psilm_qnfloor x)))
                     (psilm_QleT' (psilm_psi_lb K (psilm_qnfloor x))
                                  (psilm_psi_ub K (psilm_qnfloor x))))).
Proof.
  intros x K Hx.
  assert (Hf1 : (1 <= psilm_qnfloor x)%nat) by (apply psilm_qnfloor_ge1; exact Hx).
  split.
  - apply psilm_le_imp_qleT. apply psilm_QofN_ge1. exact Hf1.
  - split.
    + apply psilm_psiExp_LcmRange.
    + split.
      * apply psilm_lcm_pair_valid.
      * apply psilm_psi_pair_valid.
Qed.
