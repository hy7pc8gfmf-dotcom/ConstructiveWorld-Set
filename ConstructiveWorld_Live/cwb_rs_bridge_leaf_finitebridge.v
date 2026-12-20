(* Mission.  Unconditional-consistency closure deliver face (short-name world).
   Dependencies.  Stdlib (List, QArith, PeanoNat, ZArith, Lia, Lqa),
     cwb_rs_weighted, cwb_rs_induct_close, cwb_rs_induct_leaf_struct,
     cwb_rs_bridge_leaf_small.
   References.  The closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build.  coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import List PeanoNat Lia.
From Stdlib Require Import QArith.QArith ZArith.
From Stdlib Require Import Lqa.

Require Import cwb_rs_weighted.
Require Import cwb_rs_induct_close.
Require Import cwb_rs_induct_leaf_struct.
Require Import cwb_rs_bridge_leaf_small.

Open Scope Q_scope.

(* ==================== floor_div_sixty_lt, FiniteBridge 30 ======== *)

(* Source statement: the recurrence argument is strictly smaller for natural
   floor induction.  On the nat grain the floor of the sixtieth reads as
   the Euclidean quotient, and the strict drop holds from two on. *)
Theorem floor_div_sixty_lt : forall x : nat,
  zzNatLeT 2 x -> rsTnatLtT (x / 60) x.
Proof.
  intros x H2.
  apply rsTnatLtT_of_lt.
  pose proof (rsis_zzNatLeT_imp_le _ _ H2) as H2n.
  pose proof (Nat.div_mod x 60 ltac:(lia)) as Hdm.
  pose proof (Nat.mod_upper_bound x 60 ltac:(lia)) as Hmod.
  lia.
(* GRADE: M *)
Qed.

(* ==================== psi_finite_of_integer_bounds, FiniteBridge 7 *)

(* Source statement: convert a certified finite integer interval to the strict
   constant bound.  The strictness travels by the exact margin at the
   point scale; the small branch applies the proven small bound. *)
Theorem psi_finite_of_integer_bounds :
  forall B : nat,
    (forall m : nat, zzNatLeT 601 m -> zzNatLeT m B ->
        rsiQleT (rsi_psi_ub m) (rsis_slope * rsi_QofN m)%Q) ->
    forall m : nat, zzNatLeT 1 m -> zzNatLeT m B ->
      rsiQleT (rsi_psi_ub m + rsis_margin * rsi_QofN m)
              (rsis_c0 * rsi_QofN m)%Q.
Proof.
  intros B Hcert m H1 HB.
  destruct (Nat.leb 601 m) eqn:E.
  - pose proof (rsi_qleT_imp_le _ _
        (Hcert m
           (rsis_zzNatLeT_of_le 601 m (proj1 (Nat.leb_le 601 m) E))
           HB)) as Hb.
    apply rsi_le_imp_qleT.
    unfold rsis_c0, rsis_slope, rsis_margin in Hb |- *.
    lra.
  - apply Nat.leb_gt in E.
    pose proof (rsi_qleT_imp_le _ _
        (small m H1 (rsis_zzNatLeT_of_le m 600 ltac:(lia)))) as Hb.
    apply rsi_le_imp_qleT.
    unfold rsis_c0, rsis_slope, rsis_margin in Hb |- *.
    lra.
(* GRADE: T *)
Qed.

(* The pinned instance at the certified window 500000: the certificate
   is the proven join lemma psi_finite_integer of the struct leaf with its
   two declared half window antecedents, exactly the source composition. *)
Theorem psi_finite_of_integer_bounds_500000 :
  (forall m : nat, zzNatLeT 601 m -> zzNatLeT m 250600 ->
      rsiQleT (rsi_psi_ub m) (rsis_slope * rsi_QofN m)%Q) ->
  (forall m : nat, zzNatLeT 250601 m -> zzNatLeT m 500000 ->
      rsiQleT (rsi_psi_ub m) (rsis_slope * rsi_QofN m)%Q) ->
  forall m : nat, zzNatLeT 1 m -> zzNatLeT m 500000 ->
    rsiQleT (rsi_psi_ub m + rsis_margin * rsi_QofN m)
            (rsis_c0 * rsi_QofN m)%Q.
Proof.
  intros H1 H2.
  exact (psi_finite_of_integer_bounds 500000 (psi_finite_integer H1 H2)).
(* GRADE: C *)
Qed.

(* The zero assumption account of the delivered theorems. *)
Print Assumptions floor_div_sixty_lt.
Print Assumptions psi_finite_of_integer_bounds.
Print Assumptions psi_finite_of_integer_bounds_500000.
