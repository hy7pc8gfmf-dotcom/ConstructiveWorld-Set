(* Mission.  Certificate face of the second march segment: the segment
   decision cwb_dec_19, the length identity cwb_len_19, the literal bound
   cwb_lit_a, and the assembled certificate psi_certificate_19 closing the
   full five hundred thousand step march.
   Dependencies.  certs_kit, certs_data00, certs_data19, certs_face00 and
     cwb_rs_induct_close (psi_certificate_19 consumes cwb_hints_00 and
     psi_certificate_00 from the first face); standard library otherwise.
   References.  Verbatim migration of cwb_rs_induct_leaf_certs.v lines
     50082 to 50084, 50089 to 50090, 50092 to 50093 and 50128 to 50166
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
Require Import certs_data19.
Require Import certs_face00.
Import ListNotations.
Open Scope Z_scope.

Theorem cwb_dec_19 :
  zzBoolT (cwb_checkHintBlock 25600 (Z.of_nat 25600) cwb_hints_19 296583 5793100 600).
Proof. vm_compute. apply rsiId_refl. (* GRADE: T *) Qed.
Theorem cwb_len_19 : (25600 + length cwb_hints_19)%nat = 500000%nat.
Proof. vm_compute. reflexivity. (* GRADE: T *) Qed.
Theorem cwb_lit_a : zzNatLeT 25600 475600.
Proof. vm_compute. apply rsiId_refl. (* GRADE: T *) Qed.
Theorem psi_certificate_19 :
  prod (zzBoolT (cwb_checkHintBlock 25600 (Z.of_nat 25600) cwb_hints_19
                       296583 5793100 600))
       (prod (zzZEqT ((rsi_unitSum 600 + cwb_sumHints cwb_hints_00
                       + cwb_sumHints cwb_hints_19)%Z) 5793100)
             (forall m : nat, (475600 < m)%nat -> (m <= 500000)%nat ->
                zzZLeT (693148 *
                        (rsi_unitSum 600 + cwb_sumHints cwb_hints_00 +
                         cwb_sumHints (firstn (m - 25600) cwb_hints_19)))
                       (8310632 * Z.of_nat m))).
Proof.
  split.
  - exact cwb_dec_19.
  - split.
    + pose proof (rsi_zEqT_eq _ _
                    (cwb_checkHintBlock_acc cwb_hints_19 25600
                       (Z.of_nat 25600) 296583 5793100 600 cwb_dec_19)) as H19.
      pose proof (rsi_zEqT_eq _ _
                    (fst (snd psi_certificate_00))) as H00.
      apply rsi_zEqT_of.
      rewrite <- H00 in H19.
      exact H19.
    + intros m Hlo Hhi.
      pose proof (rsi_zEqT_eq _ _
                    (fst (snd psi_certificate_00))) as H00.
      pose proof cwb_len_19 as Hlen.
      rewrite <- Hlen in Hhi.
      pose proof (cwb_checkHintBlock_guard cwb_hints_19 25600 600
                    (Z.of_nat 25600) 296583 5793100 m cwb_dec_19
                    ltac:(reflexivity)
                    ltac:(exact (Nat.le_lt_trans _ _ _
                                  (cwb_zzNatLeT_imp_le _ _ cwb_lit_a) Hlo))
                    ltac:(exact Hhi)
                    ltac:(exact (Nat.le_trans _ _ _
                                  (cwb_zzNatLeT_imp_le _ _ cwb_lit_b)
                                  (Nat.lt_le_incl _ _ Hlo)))) as Hstep.
      rewrite <- H00 in Hstep.
      exact Hstep.
(* GRADE: M *)
Qed.
