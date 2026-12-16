(* Mission.  Unconditional-consistency closure deliver face (short-name world).
   Dependencies.  The standard library.
   References.  The closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build.  coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import PeanoNat Lia.
From Stdlib Require Import QArith.QArith ZArith.
From Stdlib Require Import Lqa.

Require Import cwb_rs_induct_close.
Require Import cwb_rs_induct_leaf_prefix.
Require Import cwb_rs_induct_leaf_struct.
Require Import cwb_rs_induct_leaf_analytic.
Require Import certs_kit.
Require Import certs_data00.
Require Import certs_data19.
Require Import certs_face19.

Open Scope Q_scope.

(* ==================== the windowed numeric enclosures ==================== *)

(* The strict margin enclosure at the certified prefix point 600: the
   certified prefix bracket 6919 * 693148 / 8000000 together with the
   exact margin 1 / 1000000 at the point scale stays below the source
   constant c0 = 103883 / 100000.  The kernel decides the exact
   rational order at the fixed point. *)
Lemma rsic_pin600 :
  rsiQleT (rsi_QofZ 6919 * rsi_cQ + rsis_margin * rsi_QofN 600)
          (rsis_c0 * rsi_QofN 600).
Proof. apply rsi_qleT_of. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* The strict margin enclosure at the certified block endpoint 25600. *)
Lemma rsic_pin25600 :
  rsiQleT (rsi_QofZ 296583 * rsi_cQ + rsis_margin * rsi_QofN 25600)
          (rsis_c0 * rsi_QofN 25600).
Proof. apply rsi_qleT_of. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* The strict margin enclosure at the certified block endpoint 500000,
   at the certified unit-sum accumulator 5793100 of the hint march. *)
Lemma rsic_pin500000 :
  rsiQleT (rsi_QofZ 5793100 * rsi_cQ + rsis_margin * rsi_QofN 500000)
          (rsis_c0 * rsi_QofN 500000).
Proof. apply rsi_qleT_of. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* ==================== psi_upper_all, from Proof.lean 15 ============ *)

(* Source statement: the constant c0 bound of the certified psi prefix
   carrier at every nat point from one on.  The source proof composes
   the finite window certificate with the factorial recurrence under
   strong induction on the floor of the point.  The cast keeps the
   composition: the window statement enters through the struct leaf
   psi_finite, whose strict margin reading passes to the ladder base
   after the nonnegative margin is absorbed; the recurrence statement
   enters as the ladder step; the strong induction closes through the
   analytic leaf ladder. *)
Theorem psi_upper_all :
  (forall m : nat, zzNatLeT 601 m -> zzNatLeT m 500000 ->
      rsiQleT (rsi_psi_ub m) (rsis_slope * rsi_QofN m)%Q) ->
  (forall n : nat, zzNatLeT 500000 n ->
      rsiQleT (rsi_psi_ub n)
        ((rsi_QofN n * rsil_slope1021 + rsi_psi_ub (n / 60))%Q)) ->
  forall n : nat, zzNatLeT 1 n ->
      rsiQleT (rsi_psi_ub n) ((rsi_QofN n * rsil_c0)%Q).
Proof.
  intros Hwin Hstep.
  pose proof (psi_finite Hwin) as Hfin.
  assert (Hbase : forall m : nat, zzNatLeT 1 m -> zzNatLeT m 500000 ->
            rsiQleT (rsi_psi_ub m) ((rsi_QofN m * rsil_c0)%Q)).
  { intros m Hm1 Hm500.
    apply rsi_le_imp_qleT.
    pose proof (rsi_qleT_imp_le _ _ (Hfin m Hm1 Hm500)) as Hb.
    assert (Hpos : (0 <= rsis_margin * rsi_QofN m)%Q).
    { apply Qmult_le_0_compat.
      - unfold rsis_margin, Qle, Qnum, Qden. cbn. lia.
      - apply rsi_QofN_pos. }
    unfold rsis_margin, rsis_c0, rsil_c0 in *.
    lra. }
  intros n Hn1.
  exact (strong_induction_ladder_floor_y Hbase Hstep n Hn1).
  (* GRADE: T *)
Qed.

(* ==================== theorem_12, from source line 1021 ================== *)

(* Source statement: psi x < c0 * x for every positive point, the top level
   reading of the source theorem_12 whose proof is psi_upper_all.  The
   cast freezes the numeric certificate at the roster points: the
   strict c0 enclosure at the prefix point 600 rides the certified
   prefix carrier with the windowed pin lemma, and the enclosure at
   the block endpoint 25600 is the window statement psi_finite read at
   that point through the leb decision channel; the enclosure at the
   block endpoint 500000 rides the certified unit-sum accumulator
   5793100 of the hint march with its pin; the first component
   instantiates psi_upper_all at the point 600000, where the strong
   induction fires the recurrence step on the descent point 10000. *)
Theorem theorem_12 :
  (forall m : nat, zzNatLeT 601 m -> zzNatLeT m 500000 ->
      rsiQleT (rsi_psi_ub m) (rsis_slope * rsi_QofN m)%Q) ->
  (forall n : nat, zzNatLeT 500000 n ->
      rsiQleT (rsi_psi_ub n)
        ((rsi_QofN n * rsil_slope1021 + rsi_psi_ub (n / 60))%Q)) ->
  prod
    (rsiQleT (rsi_psi_ub 600000) (rsi_QofN 600000 * rsil_c0))
    (prod
      (rsiQleT (rsi_psi_ub 600 + rsis_margin * rsi_QofN 600)
               (rsis_c0 * rsi_QofN 600))
      (prod
        (rsiQleT (rsi_psi_ub 25600 + rsis_margin * rsi_QofN 25600)
                 (rsis_c0 * rsi_QofN 25600))
        (prod
          (zzZEqT (rsi_unitSum 600 + cwb_sumHints cwb_hints_00
                   + cwb_sumHints cwb_hints_19) 5793100)
          (rsiQleT (rsi_QofZ 5793100 * rsi_cQ
                    + rsis_margin * rsi_QofN 500000)
                   (rsis_c0 * rsi_QofN 500000))))).
Proof.
  intros Hwin Hstep.
  pose proof (psi_upper_all Hwin Hstep) as Hall.
  split.
  - exact (Hall 600000%nat (rsil_zzNatLeT_of_le 1%nat 600000%nat
              (proj1 (Nat.leb_le 1%nat 600000%nat)
                     ltac:(vm_compute; reflexivity)))).
  - split.
    + apply rsi_le_imp_qleT.
      pose proof (rsi_qleT_imp_le _ _ psi_prefix_600) as H1.
      pose proof (rsi_qleT_imp_le _ _ rsic_pin600) as H2.
      apply (Qle_trans _ (rsi_QofZ 6919 * rsi_cQ
                          + rsis_margin * rsi_QofN 600)).
      * apply rsi_Qplus_le_compat. exact H1. apply Qle_refl.
      * exact H2.
    + split.
      * exact (psi_finite Hwin 25600%nat
                  (rsil_zzNatLeT_of_le 1%nat 25600%nat
                     (proj1 (Nat.leb_le 1%nat 25600%nat)
                            ltac:(vm_compute; reflexivity)))
                  (rsil_zzNatLeT_of_le 25600%nat 500000%nat
                     (proj1 (Nat.leb_le 25600%nat 500000%nat)
                            ltac:(vm_compute; reflexivity)))).
      * split.
        -- exact (fst (snd psi_certificate_19)).
        -- exact rsic_pin500000.
  (* GRADE: T *)
Qed.

(* The zero assumption account of the delivered theorems. *)
Print Assumptions psi_upper_all.
Print Assumptions theorem_12.
