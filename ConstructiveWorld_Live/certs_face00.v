(* Mission.  Certificate face of the first march segment: the segment
   decision cwb_dec_00, the length identity cwb_len_00, the small literal
   bound cwb_lit_b, and the assembled certificate psi_certificate_00 for
   the first march window.
   Dependencies.  certs_kit, certs_data00 and cwb_rs_induct_close;
     standard library otherwise.
   References.  Verbatim migration of cwb_rs_induct_leaf_certs.v lines
     50078 to 50080, 50086 to 50087, 50095 to 50096 and 50099 to 50126
     (statements and proofs unchanged).
   Constructivity.  Every statement is closed under the global context;
     the module is free of axiom carriers, proof abandonment and
     classical imports.
   Build.  coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)

From Stdlib Require Import List PeanoNat Lia.
From Stdlib Require Import QArith.QArith ZArith.
From Stdlib Require Import Lqa.
Require Import cwb_rs_induct_close.
Require Import certs_kit.
Require Import certs_data00.
Import ListNotations.
Open Scope Z_scope.

Theorem cwb_dec_00 :
  zzBoolT (cwb_checkHintBlock 600 (Z.of_nat 600) cwb_hints_00 6919 296583 600).
Proof. vm_compute. apply rsiId_refl. (* GRADE: T *) Qed.
Theorem cwb_len_00 : (600 + length cwb_hints_00)%nat = 25600%nat.
Proof. vm_compute. reflexivity. (* GRADE: T *) Qed.
Theorem cwb_lit_b : zzNatLeT 600 475600.
Proof. vm_compute. apply rsiId_refl. (* GRADE: T *) Qed.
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
(* GRADE: M *)
Qed.
