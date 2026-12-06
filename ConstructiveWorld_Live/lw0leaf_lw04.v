(* ========================================================================= *)
(* Module   : lw0leaf_lw04                                                   *)
(* Mission. Pointwise Lipschitz bounds for the sin and cos partial sums on   *)
(*   Q: for all x y B : Q and n : nat with 0 <= B, |x| <= B and |y| <= B,    *)
(*   |sin_partial n x - sin_partial n y| <= |x - y| * leibsep_abssum B n     *)
(*   and |cos_partial n x - cos_partial n y| <= |x - y| *                    *)
(*   leibsep_abssum_cos B n; both bounds are stated on the Set carrier       *)
(*   QleT' and both majorants are explicit computable Fixpoints on Q         *)
(*   summing the B^(2j)/(2j)! and B^(2j+1)/(2j+1)! terms.                    *)
(* Dependencies. Stdlib QArith, Lia, ZArith; S01_BaseRing;                   *)
(*   S02_CauchyComplete; S03_QExp; S10_KVQuantTrig; PiEnvelope;              *)
(*   UpReqIrrationalCriterion; UpReqAltSumPos; LW2TrigBridge;                *)
(*   LW0MLicBridge; LW0PiIrrational; lw0leaf_lw01; lw0leaf_lw02;             *)
(*   lw0leaf_lw03.                                                           *)
(* References. Term-by-term difference bounds sc_sin_term_diff and           *)
(*   sc_cos_term_diff of S10_KVQuantTrig; sin_partial and cos_partial are    *)
(*   the cauchy_real_sin and cauchy_real_cos projections of                  *)
(*   S10_KVQuantTrig, instantiated by the Niven chain at the selected        *)
(*   order n_sel.                                                            *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" lw0leaf_lw04.v *)
(* ========================================================================= *)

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
Require Export lw0leaf_lw01.
Require Export lw0leaf_lw02.
Require Export lw0leaf_lw03.

(* Section 1: explicit partial majorant sums. leibsep_abssum B n sums the   *)
(* even terms B^(2j)/(2j)! for j = 0..n, with base term B^0/0! = 1;         *)
(* leibsep_abssum_cos B n sums the odd terms B^(2j+1)/(2j+1)! for           *)
(* j = 0..n-1. Both are computable Fixpoints, so concrete instances         *)
(* reduce by vm_compute.                                                    *)

Fixpoint leibsep_abssum (B : Q) (n : nat) : Q :=
  match n with
  | 0%nat => q_pow B (2 * 0)%nat / q_fact (2 * 0)%nat
  | Datatypes.S m => leibsep_abssum B m
                     + (q_pow B (2 * Datatypes.S m)%nat / q_fact (2 * Datatypes.S m)%nat)
  end.

Fixpoint leibsep_abssum_cos (B : Q) (n : nat) : Q :=
  match n with
  | 0%nat => 0
  | Datatypes.S m => leibsep_abssum_cos B m
                     + (q_pow B (Datatypes.S (2 * m))%nat / q_fact (Datatypes.S (2 * m))%nat)
  end.

(* Section 2: pointwise Lipschitz bound for the sin partial sums. The       *)
(* term-by-term bound is sc_sin_term_diff of S10_KVQuantTrig; the induction *)
(* step assembles the sum bound with the triangle inequality.               *)
Lemma leibsep_sin_partial_lipschitz : forall (x y B : Q) (n : nat),
  QleT' 0 B -> QleT' (Qabs x) B -> QleT' (Qabs y) B ->
  QleT' (Qabs (sin_partial n x - sin_partial n y))
        (Qabs (x - y) * leibsep_abssum B n)%Q.
Proof.
  intros x y B n HB Hx Hy.
  apply Qle_to_QleT'.
  pose proof (QleT'_to_Qle _ _ HB) as HB'.
  pose proof (QleT'_to_Qle _ _ Hx) as Hx'.
  pose proof (QleT'_to_Qle _ _ Hy) as Hy'.
  induction n as [| n IH].
  - simpl. apply QleT'_to_Qle.
    apply (sc_sin_term_diff x y B 0); assumption.
  - simpl sin_partial. simpl leibsep_abssum.
    apply (Qle_trans _ (Qabs (sin_partial n x - sin_partial n y)
                        + Qabs (sin_term (Datatypes.S n) x
                                - sin_term (Datatypes.S n) y))).
    + assert (Halg : (Qabs ((sin_partial n x + sin_term (Datatypes.S n) x)
                            - (sin_partial n y + sin_term (Datatypes.S n) y)))%Q ==
                     (Qabs ((sin_partial n x - sin_partial n y)
                            + (sin_term (Datatypes.S n) x
                               - sin_term (Datatypes.S n) y)))%Q)
        by (apply Qabs_wd; ring).
      rewrite Halg. apply Qabs_triangle.
    + assert (Heq : (Qabs (x - y) * leibsep_abssum B (Datatypes.S n))%Q ==
                    (Qabs (x - y) * leibsep_abssum B n
                     + Qabs (x - y)
                       * (q_pow B (2 * Datatypes.S n) / q_fact (2 * Datatypes.S n)))%Q)
        by (simpl; ring).
      rewrite Heq. apply Qplus_le_compat.
      * exact IH.
      * apply QleT'_to_Qle.
        apply (sc_sin_term_diff x y B (Datatypes.S n)); assumption.
Defined.

(* Section 3: pointwise Lipschitz bound for the cos partial sums. The       *)
(* term-by-term bound is sc_cos_term_diff of S10_KVQuantTrig; the base      *)
(* step uses cos_term 0 x = cos_term 0 y = 1. These bounds slack-quantify   *)
(* the exact endpoints of the pin chain, sin at 0 and cos at -1.            *)
Lemma leibsep_cos_partial_lipschitz : forall (x y B : Q) (n : nat),
  QleT' 0 B -> QleT' (Qabs x) B -> QleT' (Qabs y) B ->
  QleT' (Qabs (cos_partial n x - cos_partial n y))
        (Qabs (x - y) * leibsep_abssum_cos B n)%Q.
Proof.
  intros x y B n HB Hx Hy.
  apply Qle_to_QleT'.
  pose proof (QleT'_to_Qle _ _ HB) as HB'.
  pose proof (QleT'_to_Qle _ _ Hx) as Hx'.
  pose proof (QleT'_to_Qle _ _ Hy) as Hy'.
  induction n as [| n IH].
  - simpl leibsep_abssum_cos.
    assert (Hz : cos_term 0 x - cos_term 0 y == 0)
      by (unfold cos_term; simpl; ring).
    rewrite Hz. rewrite Qmult_0_r. apply Qle_refl.
  - simpl cos_partial. simpl leibsep_abssum_cos.
    apply (Qle_trans _ (Qabs (cos_partial n x - cos_partial n y)
                        + Qabs (cos_term (Datatypes.S n) x
                                - cos_term (Datatypes.S n) y))).
    + assert (Halg : (Qabs ((cos_partial n x + cos_term (Datatypes.S n) x)
                            - (cos_partial n y + cos_term (Datatypes.S n) y)))%Q ==
                     (Qabs ((cos_partial n x - cos_partial n y)
                            + (cos_term (Datatypes.S n) x
                               - cos_term (Datatypes.S n) y)))%Q)
        by (apply Qabs_wd; ring).
      rewrite Halg. apply Qabs_triangle.
    + assert (Heq : (Qabs (x - y) * leibsep_abssum_cos B (Datatypes.S n))%Q ==
                    (Qabs (x - y) * leibsep_abssum_cos B n
                     + Qabs (x - y)
                       * (q_pow B (Datatypes.S (2 * n)) / q_fact (Datatypes.S (2 * n))))%Q)
        by (simpl; ring).
      rewrite Heq. apply Qplus_le_compat.
      * exact IH.
      * apply QleT'_to_Qle.
        apply (sc_cos_term_diff x y B n); assumption.
Defined.

(* Exit audit: public names, including the ones re-exported from the        *)
(* earlier leaves.                                                          *)
Check leibsep_gate_open_true.
Check leibsep_q_kernel_guarded.
Check leibsep_piL_metric_proj.
Check leibsep_metric_pi_transport.
Check leibsep_pi_sep_alpha_guarded.
Check leibsep_qabs_le_two.
Check leibsep_q_band.
Check leibsep_q_band_upper_QleT'.
Check leibsep_q_band_pos.
Check leibsep_metric_band_of_window.
Check leibsep_qnat_mul.
Check leibsep_Wb_poly_nat.
Check leibsep_Wb_cross.
Check leibsep_Wb_ratio_bound_slack.
Check leibsep_Wb_lt01_slack.
Check leibsep_Wb_seq_dec_strict_slack.
Check leibsep_abssum.
Check leibsep_abssum_cos.
Check leibsep_sin_partial_lipschitz.
Check leibsep_cos_partial_lipschitz.

(* Closure audit: every theorem above is Closed under the global context.   *)
Print Assumptions leibsep_gate_open_true.
Print Assumptions leibsep_qabs_low.
Print Assumptions leibsep_q_kernel_guarded.
Print Assumptions leibsep_piL_metric_proj.
Print Assumptions leibsep_metric_pi_transport.
Print Assumptions leibsep_pi_sep_alpha_guarded.
Print Assumptions leibsep_gate_sample_zero.
Print Assumptions leibsep_gate_sample_three.
Print Assumptions leibsep_qabs_le_two.
Print Assumptions leibsep_q_band.
Print Assumptions leibsep_q_band_upper_QleT'.
Print Assumptions leibsep_q_band_pos.
Print Assumptions leibsep_metric_band_of_window.
Print Assumptions leibsep_qnat_mul.
Print Assumptions leibsep_Wb_poly_nat.
Print Assumptions leibsep_Wb_cross.
Print Assumptions leibsep_Wb_ratio_bound_slack.
Print Assumptions leibsep_Wb_lt01_slack.
Print Assumptions leibsep_Wb_seq_dec_strict_slack.
Print Assumptions leibsep_sin_partial_lipschitz.
Print Assumptions leibsep_cos_partial_lipschitz.
