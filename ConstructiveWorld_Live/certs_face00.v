(* Mission. Certificate face 00: dec/len/lit_b and psi_certificate_00. *)
(* References. cwb_rs_induct_leaf_certs.v L50078-80, L50086-87, L50095-96, L50099-126 (verbatim); ZB19 certs-split module set. *)
(* Dependencies. certs_kit + certs_data00 (+ cwb_rs_induct_close via kit Require Import). *)
(* Constructivity. Statements carry their decision faces on Set (zzBoolT/zzNatLeT/zzZEqT/zzZLeT comparators); axiom-free; no vm_cast_no_check. *)
(* Build. coqc bytecode compiler against the ConstructiveWorld_Live root; four-cert gate re-issued in place (rc/PA/magic/mtime). *)
(* ========================================================================= *)
(* Imports carried verbatim from the source file (L9-14); the upstream     *)
(* cwb_rs_induct_close face re-exports zzBoolT/zzNatLeT via Require Import.*)
From Stdlib Require Import List PeanoNat Lia.
From Stdlib Require Import QArith.QArith ZArith.
From Stdlib Require Import Lqa.
Require Import cwb_rs_induct_close.
Import ListNotations.
Open Scope Z_scope.
Require Import certs_kit.
Require Import certs_data00.

Theorem cwb_dec_00 :
  zzBoolT (cwb_checkHintBlock 600 (Z.of_nat 600) cwb_hints_00 6919 296583 600).
Proof. vm_compute. exact rsiId_refl. Qed.
Theorem cwb_len_00 : (600 + length cwb_hints_00)%nat = 25600%nat.
Proof. vm_compute. reflexivity. Qed.
Theorem cwb_lit_b : zzNatLeT 600 475600.
Proof. vm_compute. exact rsiId_refl. Qed.
Theorem psi_certificate_00 :
  prod (zzBoolT (cwb_checkHintBlock 600 (Z.of_nat 600) cwb_hints_00 6919
                       296583 600))
       (prod (zzZEqT ((rsi_unitSum 600 + cwb_sumHints cwb_hints_00)%Z) 296583)
             (forall m : nat, (600 < m)%nat -> (m <= 25600)%nat ->
                zzZLeT (693148 *
                        (rsi_unitSum 600 +
                         cwb_sumHints (firstn (m - 600) cwb_hints_00)))
                       (8310632 * Z.of_nat m))).
Proof.
  split.
  - exact cwb_dec_00.
  - split.
    + pose proof (rsi_zEqT_eq _ _
                    (cwb_checkHintBlock_acc cwb_hints_00 600 (Z.of_nat 600)
                       6919 296583 600 cwb_dec_00)) as Hacc.
      pose proof (rsi_zEqT_eq _ _ rsi_unitSum_600_pin) as H600.
      apply rsi_zEqT_of. rewrite H600, Hacc. reflexivity.
    + intros m Hlo Hhi.
      pose proof (rsi_zEqT_eq _ _ rsi_unitSum_600_pin) as H600.
      rewrite H600.
      pose proof cwb_len_00 as Hlen.
      rewrite <- Hlen in Hhi.
      exact (cwb_checkHintBlock_guard cwb_hints_00 600 600 (Z.of_nat 600)
               6919 296583 m cwb_dec_00 ltac:(reflexivity)
               ltac:(exact Hlo) ltac:(exact Hhi)
               ltac:(exact (Nat.lt_le_incl _ _ Hlo))).
Qed.
