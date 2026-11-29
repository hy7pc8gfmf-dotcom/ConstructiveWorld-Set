(* ========================================================================= *)
(* Module   : LW3CondSep                                                     *)
(* Mission. Two conditional separation theorems around the integer           *)
(*  functional value K(p,N) plus one anchor datum. (C2) if the unscaled      *)
(*  growth quantity of the Hermite node family is below one, so is the       *)
(*  absolute value of K(p,N). (C4) under the nonzero polynomial witness,     *)
(*  vanishing of the evaluation at the constructive constant e, the E-slot   *)
(*  gap witness and the growth threshold, the positive rational separation   *)
(*  witness is assembled from the carrier transfer, C2 and the apartness     *)
(*  exit; the anchor pins the anchor growth datum to 2452.                   *)
(* Dependencies. S01_BaseRing (Id, And, id_refl); S02_CauchyComplete (QltT,  *)
(*  qleT'_ltT_ltT, qltT_eq_compat_l, qeqT_imp_qeq, real_eq/lt/zero/const);   *)
(*  S03_QExp (real_metric); LW1ZPoly (zpoly); LW2Hermite (lw2_lambda,        *)
(*  lw2_node); LW2IntegMachine (lw2_exp_L); LW3ETranscendental (lw3_qnz,     *)
(*  lw3_Kinst_spec, lw3_Qabs_congr, lw3_e_trans_exit); LW3FamScale (p381,    *)
(*  N1_381); LW3GenFill (lw391_wsum_unscaled, lw391_lambda_upper_unscaled);  *)
(*  LW3P2Carrier (tlw379_p2carrier); Stdlib QArith/ZArith/List.              *)
(* References. lw3_e_transcendental (Section 12, LW3ETranscendental);        *)
(*  tlw379_p2carrier (LW3P2Carrier); NsepBudgetVerify header form.           *)
(* Constructivity. All faces Set-sorted: premises lw3_nz / real_eq / lw3_qnz *)
(*  (enumerated data, Cauchy data, Boolean witness) and QltT (Id-on-bool);   *)
(*  conclusion sigT over Q with the S01 Set-carrier product And (QltT and    *)
(*  real_lt both Set-carried), mirroring the library master form. Zero       *)
(*  axioms, zero classical logic, zero admits. No Qed: every piece closes   *)
(*  Defined, witness terms transparent and extractable. The                 *)
(*  E-slot witness converts to tlw379_p2carrier's Id-on-bool carrier in     *)
(*  the proof body (case analysis, inversion); no vm_compute.               *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" LW3CondSep.v   *)
(*  (workdir = this sandbox directory).                                      *)
(* ========================================================================= *)
From Stdlib Require Import QArith ZArith List.
From Stdlib Require Import QArith.Qabs.
From Stdlib Require Import QArith_base.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import LW1ZPoly.
Require Import LW2Hermite.
Require Import LW2IntegMachine.
Require Import LW3ETranscendental.
Require Import LW3FamScale.
Require Import LW3GenFill.
Require Import LW3P2Carrier.
(* LW1ZPoly opens Z_scope at file level and the open leaks through the      *)
(* Require chain, so the rational scope is reopened here; every numeral     *)
(* occurrence keeps an explicit scope annotation.                           *)
Local Open Scope Q_scope.

(* ===== C2.  The conditional below-one theorem on the unscaled line. ===== *)

(* The growth threshold transfers to the integer functional value: once    *)
(* the unscaled growth quantity falls below one, the absolute value of the *)
(* lambda functional does too, and the spectral upper bound moves the      *)
(* strict comparison onto the integer functional value with its unit       *)
(* denominator.                                                            *)
Theorem tlw399_c2_lambda_lt1_cond :
  forall (p : zpoly) (N : nat),
    QltT (lw391_wsum_unscaled p N) (1 # 1)%Q ->
    QltT (Qabs ((lw3_Kinst p N) # 1)%Q) (1 # 1)%Q.
Proof.
  intros p N Hlt.
  apply (qltT_eq_compat_l
           (Qabs (lw2_lambda (lw3_nodecount p N)
                    (lw3_fbuild p (lw3_deg p) N)))
           (Qabs ((lw3_Kinst p N) # 1)%Q)
           (1 # 1)%Q
           (lw3_Qabs_congr _ _
              (qeqT_imp_qeq _ _ (lw3_Kinst_spec p N)))
           (qleT'_ltT_ltT _ _ _
              (lw391_lambda_upper_unscaled p N) Hlt)).
Defined.

(* ===== C4.  The conditional assembly theorem (the Case-A-prime face). ==== *)

(* The full conditional form: the nonzero polynomial witness, the          *)
(* vanishing of the polynomial evaluation at the constructive constant e,  *)
(* the explicit standing premise holding the E-slot analytic half, and the *)
(* growth threshold together produce the separation witness.  The chain    *)
(* rides the C1 carrier for the K nonzero witness, the C2 theorem for the  *)
(* strict below-one comparison, and the apartness exit for the witness.    *)
Theorem tlw399_c4_full_cond1 :
  forall (p : zpoly) (N : nat),
    lw3_nz p ->
    real_eq (lw3_evalr p lw3_e) real_zero ->
    lw3_qnz (lw2_exp_L (1 # 1)%Q
              (length (lw3_fbuild p (lw3_deg p) N))
              (lw3_fbuild p (lw3_deg p) N)
              (lw2_node (Datatypes.S (lw3_nodecount p N)))) ->
    QltT (lw391_wsum_unscaled p N) (1 # 1)%Q ->
    sigT (fun c : Q => And (QltT 0 c)
      (real_lt (real_const c)
         (real_metric (lw3_evalr p lw3_e) real_zero))).
Proof.
  intros p N Hnz Hpzero Hgap Hlt.
  (* The E-slot Boolean witness, rewritten into the Id-on-bool carrier     *)
  (* form consumed by the C1 carrier.                                      *)
  assert (Hgap_id : @Id bool false (Qeq_bool (lw2_exp_L (1 # 1)%Q
              (length (lw3_fbuild p (lw3_deg p) N))
              (lw3_fbuild p (lw3_deg p) N)
              (lw2_node (Datatypes.S (lw3_nodecount p N)))) 0%Q)).
  { unfold lw3_qnz in Hgap.
    remember (Qeq_bool (lw2_exp_L (1 # 1)%Q
              (length (lw3_fbuild p (lw3_deg p) N))
              (lw3_fbuild p (lw3_deg p) N)
              (lw2_node (Datatypes.S (lw3_nodecount p N)))) 0%Q) as b
      eqn:HG in Hgap |- *.
    destruct b.
    - cbn in Hgap. destruct Hgap.
    - exact (@id_refl bool false). }
  (* The C1 carrier moves the nonzero witness onto the integer functional  *)
  (* value; boolean case analysis and constructor inversion extract the    *)
  (* standard nonzero shape.                                               *)
  assert (HK : lw3_Kinst p N <> 0%Z).
  { intro Hz.
    pose proof (tlw379_p2carrier p N Hnz Hpzero Hgap_id) as Hf.
    rewrite Hz in Hf. cbn in Hf. inversion Hf. }
  exact (lw3_e_trans_exit p N HK (tlw399_c2_lambda_lt1_cond p N Hlt)).
Defined.

(* ===== The anchor growth datum. ===== *)

(* The growth quantity at the anchor polynomial and first exponent equals  *)
(* 2452: the threshold premise is decidable at the anchor and its gap to   *)
(* one is exactly 2451, which records why the conditional premises of the  *)
(* two theorems above are not discharged there.                            *)
Definition tlw399_anchor_B_p381 :
  match Qeq_bool (lw391_wsum_unscaled p381 N1_381) (2452 # 1)%Q with
  | true => unit
  | false => Empty_set
  end := tt.

(* ===== Assumption audit. ===== *)

Print Assumptions tlw399_c2_lambda_lt1_cond.
Print Assumptions tlw399_c4_full_cond1.
Print Assumptions tlw399_anchor_B_p381.

From Stdlib Require Import Extraction.
Separate Extraction p381 N1_381.
