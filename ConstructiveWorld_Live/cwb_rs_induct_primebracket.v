(* ===================================================================== *)
(* File        : cwb_rs_induct_primebracket.v                            *)
(* Mission. Per-prime linear majorant family: the artanh substitution   *)
(*   value rsi_tq_p with its range faces (rsi_tq_p_ge0, rsi_tq_p_lt1,   *)
(*   rsi_div_mult_le), the certified bracket carriers (rsi_prime_lnub,  *)
(*   rsi_prime_lnlb) with validity and refinement, the prime roster     *)
(*   rsi_primes600, the per-unit scale rsi_cQ, the per-unit kernel      *)
(*   test rsi_prime_ok, whole-roster kernel decision                    *)
(*   rsi_prime_roster_check, bridge rsi_prime_pins_bridge. Carries the  *)
(*   heaviest vm_compute pin (roster decision at monolith line 821).    *)
(* Source. Lines 665-831 of the retired monolith cwb_rs_induct.v        *)
(*   (966 lines, 94 statement openers), split into seven leaves;        *)
(*   statement faces migrate verbatim.                                  *)
(* Dependencies. Leaf deps: cwb_rs_induct_carriers (rsiQleT,            *)
(*   rsi_qleT_of, rsi_le_imp_qleT), cwb_rs_induct_basescan              *)
(*   (rsi_is_primeZ, rsi_seqZ), cwb_rs_induct_unitmarch                 *)
(*   (rsi_logUnitsZ), cwb_rs_induct_qkit (rsi_QofZ, the atanh kit),     *)
(*   cwb_rs_induct_ln2 (rsi_ln2_hi, rsi_ln2_lo, the ln2 faces).         *)
(* Constructivity. Pure constructive face over nat, Z and Q; no Reals and*)
(*   no classical imports; kernel-closed (Print Assumptions clean);     *)
(*   coqc 9.3.0 rc=0, vo magic 436f7121 000160bc, .vo newer than        *)
(*   source; registered in order.txt.                                   *)
(* Build. coqc 9.3.0, -native-compiler no -q, -Q tree mapping; rc=0     *)
(*   gate, .vo newer than source; custodian: wall9 landing line.        *)
(* ===================================================================== *)

From Stdlib Require Import List PeanoNat Lia.
From Stdlib Require Import QArith.QArith ZArith.
From Stdlib Require Import Lqa.

Require Import cwb_rs_induct_carriers.
Require Import cwb_rs_induct_basescan.
Require Import cwb_rs_induct_unitmarch.
Require Import cwb_rs_induct_qkit.
Require Import cwb_rs_induct_ln2.

Open Scope Q_scope.

(* ==================== Section 6. Per-prime linear majorant family ==================== *)

(* The artanh substitution value of the scaled prime split: with
   l = log2 p and 2 ^ l <= p, the value t = (p - 2 ^ l) / (p + 2 ^ l)
   sits in [0, 1).  Real-layer reading (annotation): the term
   2 * artanh t is exactly ln(p / 2 ^ l), so ln p = l * ln 2 + 2 * artanh t. *)
Definition rsi_tq_p (p : Z) : Q :=
  rsi_QofZ (p - Z.pow 2 (Z.log2 p)) / rsi_QofZ (p + Z.pow 2 (Z.log2 p)).

Lemma rsi_tq_p_ge0 : forall p : Z, (0 < p)%Z -> (0 <= rsi_tq_p p)%Q.
Proof.
  intros p Hp. unfold rsi_tq_p, Qdiv.
  apply Qmult_le_0_compat.
  - apply rsi_QofZ_pos.
    destruct (Z.log2_spec p Hp) as [Hlo _]. lia.
  - apply Qinv_le_0_compat. apply rsi_QofZ_pos. lia.
Qed.

(* The division-order face: a quotient at least one puts the divisor
   under the dividend. *)
Lemma rsi_div_mult_le : forall x y : Q,
  (0 < y)%Q -> (1 <= x / y)%Q -> (y <= x)%Q.
Proof.
  intros x y Hy Hc.
  pose proof (proj2 (Qmult_le_r 1 (x / y) y Hy) Hc) as H1.
  rewrite Qmult_1_l in H1.
  assert (Heq : ((x / y) * y == x)%Q).
  { rewrite (Qmult_comm (x / y) y). rewrite Qmult_div_r.
    2:{ intro Hz. rewrite Hz in Hy. cbn [Qnum Qden] in Hy. discriminate. }
    reflexivity. }
  rewrite Heq in H1. exact H1.
Qed.

Lemma rsi_tq_p_lt1 : forall p : Z, (0 < p)%Z -> (rsi_tq_p p < 1)%Q.
Proof.
  intros p Hp. apply (Qnot_le_lt 1 (rsi_tq_p p)).
  intro Hc.
  assert (Hden : (0 < rsi_QofZ (p + Z.pow 2 (Z.log2 p)))%Q).
  { assert (Hnn : (0 <= Z.log2 p)%Z) by apply Z.log2_nonneg.
    pose proof (Z.pow_pos_nonneg 2 (Z.log2 p) ltac:(lia) Hnn) as Hp2.
    unfold rsi_QofZ, Qlt, Qnum, Qden. cbn [Qnum Qden].
    apply Z.compare_lt_iff. lia. }
  unfold rsi_tq_p in Hc.
  pose proof (rsi_div_mult_le (rsi_QofZ (p - Z.pow 2 (Z.log2 p)))
                              (rsi_QofZ (p + Z.pow 2 (Z.log2 p))) Hden Hc) as H1.
  unfold rsi_QofZ, Qle, Qnum, Qden in H1. cbn [Qnum Qden] in H1.
  assert (Hnn : (0 <= Z.log2 p)%Z) by apply Z.log2_nonneg.
  pose proof (Z.pow_pos_nonneg 2 (Z.log2 p) ltac:(lia) Hnn) as Hp2.
  lia.
Qed.

(* The certified per-prime upper bracket carrier: the scaled ln 2
   carrier plus the depth-20 atanh upper carrier of the scaled split.
   Real-layer reading (annotation): this upper-brackets ln p. *)
Definition rsi_prime_lnub (p : Z) : Q :=
  Qred (rsi_QofZ (Z.log2 p) * rsi_ln2_hi
        + 2 * (rsi_atanhQ_sum 20 (rsi_tq_p p)
               + rsi_atanhQ_tail 20 (rsi_tq_p p))).

(* The matching lower carrier of the same split. *)
Definition rsi_prime_lnlb (p : Z) : Q :=
  Qred (rsi_QofZ (Z.log2 p) * rsi_ln2_lo
        + 2 * rsi_atanhQ_sum 20 (rsi_tq_p p)).

(* The per-prime bracket pair is valid. *)
Theorem rsi_prime_pair_valid : forall p : Z, (0 < p)%Z ->
  rsiQleT (rsi_prime_lnlb p) (rsi_prime_lnub p).
Proof.
  intros p Hp. apply rsi_le_imp_qleT.
  pose proof (rsi_qleT_imp_le _ _ rsi_ln2_pair_valid) as Hlo.
  assert (Hpos : (0 <= rsi_atanhQ_tail 20 (rsi_tq_p p))%Q).
  { apply rsi_atanhQ_tail_pos;
      [ apply (rsi_tq_p_ge0 p Hp) | apply (rsi_tq_p_lt1 p Hp) ]. }
  assert (Hk0 : (0 <= rsi_QofZ (Z.log2 p))%Q).
  { apply rsi_QofZ_pos. apply Z.log2_nonneg. }
  unfold rsi_prime_lnlb, rsi_prime_lnub.
  apply (rsi_Qle_red_r _ (Qred (rsi_QofZ (Z.log2 p) * rsi_ln2_hi
                                + 2 * (rsi_atanhQ_sum 20 (rsi_tq_p p)
                                       + rsi_atanhQ_tail 20 (rsi_tq_p p))))
           (rsi_QofZ (Z.log2 p) * rsi_ln2_hi
            + 2 * (rsi_atanhQ_sum 20 (rsi_tq_p p)
                   + rsi_atanhQ_tail 20 (rsi_tq_p p)))).
  - apply rsi_Qred_le.
    apply rsi_Qplus_le_compat.
    + apply (Qmult_le_compat_nonneg (rsi_QofZ (Z.log2 p))
                                    (rsi_QofZ (Z.log2 p))
                                    rsi_ln2_lo rsi_ln2_hi).
      * split. exact Hk0. apply Qle_refl.
      * split.
        -- exact (rsi_qleT_imp_le _ _ rsi_merc_pos).
        -- exact Hlo.
    + apply (Qmult_le_compat_nonneg 2 2
                (rsi_atanhQ_sum 20 (rsi_tq_p p))
                (rsi_atanhQ_sum 20 (rsi_tq_p p)
                 + rsi_atanhQ_tail 20 (rsi_tq_p p))).
      * split; lra.
      * split.
        -- apply rsi_atanhQ_sum_pos. apply (rsi_tq_p_ge0 p Hp).
        -- apply rsi_Qle_plus_r. exact Hpos.
  - apply Qred_correct.
Qed.

(* Deepening the series keeps the deepened lower carrier inside the
   depth-20 upper carrier. *)
Theorem rsi_prime_refine : forall p : Z, (0 < p)%Z ->
  rsiQleT (rsi_QofZ (Z.log2 p) * rsi_ln2_lo
           + 2 * rsi_atanhQ_sum 21 (rsi_tq_p p))
          (rsi_prime_lnub p).
Proof.
  intros p Hp. apply rsi_le_imp_qleT.
  pose proof (rsi_qleT_imp_le _ _ rsi_ln2_deepen) as Hdeep.
  pose proof (rsi_qleT_imp_le _ _
    (rsi_atanhQ_refine 20 (rsi_tq_p p) (rsi_tq_p_ge0 p Hp) (rsi_tq_p_lt1 p Hp)))
    as Href.
  pose proof (rsi_qleT_imp_le _ _ rsi_ln2_pair_valid) as Hlo.
  assert (Hk0 : (0 <= rsi_QofZ (Z.log2 p))%Q).
  { apply rsi_QofZ_pos. apply Z.log2_nonneg. }
  unfold rsi_prime_lnub.
  apply (rsi_Qle_red_r _ (Qred (rsi_QofZ (Z.log2 p) * rsi_ln2_hi
                                + 2 * (rsi_atanhQ_sum 20 (rsi_tq_p p)
                                       + rsi_atanhQ_tail 20 (rsi_tq_p p))))
           (rsi_QofZ (Z.log2 p) * rsi_ln2_hi
            + 2 * (rsi_atanhQ_sum 20 (rsi_tq_p p)
                   + rsi_atanhQ_tail 20 (rsi_tq_p p)))).
  apply rsi_Qplus_le_compat.
  - apply (Qmult_le_compat_nonneg (rsi_QofZ (Z.log2 p))
                                  (rsi_QofZ (Z.log2 p))
                                  rsi_ln2_lo rsi_ln2_hi).
    * split. exact Hk0. apply Qle_refl.
    * split.
      -- exact (rsi_qleT_imp_le _ _ rsi_merc_pos).
      -- exact Hlo.
  - apply (Qmult_le_compat_nonneg 2 2
              (rsi_atanhQ_sum 21 (rsi_tq_p p))
              (rsi_atanhQ_sum 20 (rsi_tq_p p)
               + rsi_atanhQ_tail 20 (rsi_tq_p p))).
    * split; lra.
    * split.
      -- apply (rsi_atanhQ_sum_pos 21 (rsi_tq_p p) (rsi_tq_p_ge0 p Hp)).
      -- exact Href.
  - apply Qred_correct.
Qed.

(* The roster of primes in [2..601] and the per-entry donor scale
   comparison. *)
Definition rsi_primes600 : list Z := filter rsi_is_primeZ (rsi_seqZ 600 2).

Definition rsi_cQ : Q := Qmake 693148 8000000.

Definition rsi_prime_ok (p : Z) : bool :=
  Qle_bool (rsi_prime_lnub p) (rsi_QofZ (rsi_logUnitsZ p) * rsi_cQ).

(* The kernel decision over the whole roster: every prime in [2..601]
   carries its certified upper bracket below the donor per-unit scale.
   Pure rational arithmetic over the binary images, kernel-checked. *)
Theorem rsi_prime_roster_check : zzBoolT (forallb rsi_prime_ok rsi_primes600).
Proof. vm_compute. exact rsiId_refl. Qed.

(* The bridge from the kernel decision to the per-prime carrier face. *)
Theorem rsi_prime_pins_bridge : forall p : Z, In p rsi_primes600 ->
  rsiQleT (rsi_prime_lnub p) (rsi_QofZ (rsi_logUnitsZ p) * rsi_cQ).
Proof.
  intros p Hin.
  pose proof (rsi_boolT_true _ rsi_prime_roster_check) as Hfl.
  pose proof (proj1 (forallb_forall rsi_prime_ok rsi_primes600) Hfl p Hin) as Hall.
  apply rsi_qleT_of. exact Hall.
Qed.
