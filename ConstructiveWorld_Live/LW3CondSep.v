(* LW3CondSep.v
   Mission.  M3 Case-C layered form, last two layers.  C2 (|lambda|<1):
   unscaled growth below one forces the integer functional absolute value
   below one (391 bound via spectral bridge + strict comparison).  C4:
   nonzero polynomial, E-slot gap carrier and growth threshold premises
   assemble the separation witness from the 379 carrier form, C2 above
   and the contradiction exit (394 Case-C rows verbatim; tlw399_ prefix
   keeps final-form name slots free).  Anchor growth datum pin (2452).
   Dependencies.  LW3ETranscendental (read-only master) + closure
   S01/S02/S03/LW0/LW1/LW2; LW3P2Prod; LW3P2Carrier (C1); LW3GenFill
   (C3); 391 spectral vo line famscale/fill/vtsum/dual (read-only).
   References.  E-STAGING-LW0-GAPASUME (C4 E-slot gap = explicit carrier
   slot, zero-change promotion later); E-STAGING-LW0-NOEVALIFT (assembly
   rides in-file lemmas and data bridges); attn _tlw394 Case-C pack;
   attn _tlw391 receipt sec.6 tail.
   Constructivity.  All statement faces Set: lw3_nz enumeration, real_eq
   data, lw3_qnz boolean witness, QltT Id-bool premises; sigT + And +
   QltT conclusion (394 Case-A-prime face); zero global assumptions,
   zero proof abandonment, zero new propositions; equalities only inside
   proofs; the extraction union carries data names only (match-type pin
   yields magic under erasure, 391 craft).
   Build.  cpu_guard wrapped rocq c -native-compiler no -q -Q . "" in
   the Set worktree Live tree.  Header rewritten to English five fields
   (gate4/CJK law); theorems byte-conserved with Main; two proof-body
   relays + E2 pin relay (anchor datum -> world Id-bool face). *)
Require Import QArith Lia Arith ZArith List.
From Stdlib Require Import QArith.Qabs.
From Stdlib Require Import QArith_base.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import LW0QPoly.
Require Import LW1ZPoly.
Require Import LW2Hermite.
Require Import LW2IntegMachine.
Require Import LW0FactGrowth.
Require Import LW2UpperBound.
Require Import LW2NivenInt.
Require Import LW3ETranscendental.
Require Import LW3P2Prod.
Require Import LW3DualBridge.
Require Import LW3JointFill.
Require Import LW3VarTSumBound.
Require Import LW3FamScale.
Require Import LW3P2Carrier.
Require Import LW3GenFill.
(* LW1ZPoly opens Z_scope at file level and the open leaks through the      *)
(* Require chain, so the bare numeral default would land on Z; reopen the   *)
(* rational scope for this file.  Every nat/Z occurrence carries an explicit *)
(* scope annotation, so no reading changes.                                 *)
Local Open Scope Q_scope.

(* ===== C2.  The conditional below-one theorem on the unscaled line. ===== *)

(* The growth threshold transfers to the integer functional value: once    *)
(* the unscaled growth quantity falls below one, the absolute value of the *)
(* lambda functional does too, and the spectral bridge then moves the      *)
(* strict comparison onto the integer functional value with its unit       *)
(* denominator.                                                            *)
Theorem tlw399_c2_lambda_lt1_cond :
  forall (p : zpoly) (N : nat),
    QltT (lw391_wsum_unscaled p N) (1 # 1)%Q ->
    QltT (Qabs ((lw3_Kinst p N) # 1)%Q) (1 # 1)%Q.
Proof.
  intros p N Hlt.
  assert (Hlam : lw2_lambda (lw3_nodecount p N)
                   (lw3_fbuild p (lw3_deg p) N)
                 == ((lw3_Kinst p N) # 1)%Q)
    by exact (qeqT_imp_qeq _ _ (lw3_Kinst_spec p N)).
  exact (qltT_eq_compat_l
           (Qabs (lw2_lambda (lw3_nodecount p N)
                   (lw3_fbuild p (lw3_deg p) N)))
           (Qabs ((lw3_Kinst p N) # 1)%Q)
           (1 # 1)%Q
           (lw3_Qabs_congr _ _ Hlam)
           (qleT'_ltT_ltT _ _ _
              (lw391_lambda_upper_unscaled p N) Hlt)).
Qed.

(* ===== C4.  The conditional assembly theorem (the Case-A-prime face). ==== *)

(* The full conditional form: the nonzero polynomial witness, the          *)
(* vanishing of the polynomial evaluation at the constructive constant e,  *)
(* the explicit standing premise holding the E-slot analytic half, and the *)
(* growth threshold together produce the separation witness.  The chain    *)
(* rides the C1 carrier for the K nonzero witness, the C2 theorem for the  *)
(* strict below-one comparison, and the contradiction exit for the         *)
(* witness; all premises are Set-sorted and the main statement stays       *)
(* untouched.                                                              *)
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
  (* Face relay: the Set-world carrier rides the Id-bool witness face;   *)
  (* relay the lw3_qnz enumeration face onto it around tlw379_p2carrier. *)
  assert (Hgapid : @Id bool false
                     (Qeq_bool (lw2_exp_L (1 # 1)%Q
                        (length (lw3_fbuild p (lw3_deg p) N))
                        (lw3_fbuild p (lw3_deg p) N)
                        (lw2_node (Datatypes.S (lw3_nodecount p N)))) 0%Q)).
  { unfold lw3_qnz in Hgap.
    destruct (Qeq_bool (lw2_exp_L (1 # 1)%Q
              (length (lw3_fbuild p (lw3_deg p) N))
              (lw3_fbuild p (lw3_deg p) N)
              (lw2_node (Datatypes.S (lw3_nodecount p N)))) 0%Q) eqn:Eb.
    - try (rewrite Eb in Hgap). cbn in Hgap. destruct Hgap.
    - try (rewrite Eb). exact id_refl. }
  assert (HP2 : lw3_qnz ((lw3_Kinst p N) # 1)%Q).
  { pose proof (tlw379_p2carrier p N Hnz Hpzero Hgapid) as Hid.
    unfold lw3_qnz.
    destruct (Qeq_bool ((lw3_Kinst p N) # 1)%Q 0%Q) eqn:Eb.
    - try (rewrite Eb in Hid). inversion Hid.
    - exact tt. }
  assert (HK : lw3_Kinst p N <> 0%Z).
  { intro Hz. unfold lw3_qnz in HP2.
    rewrite Hz in HP2. rewrite Qeq_bool_refl in HP2.
    cbn in HP2. destruct HP2. }
  exact (lw3_e_trans_exit p N HK (tlw399_c2_lambda_lt1_cond p N Hlt)).
Qed.

(* ===== The anchor growth datum. ===== *)

(* The growth quantity at the anchor polynomial and first exponent equals  *)
(* 2452: the threshold premise is decidable at the anchor and its gap to   *)
(* one is exactly 2451, which records why the conditional premises of the  *)
(* two theorems above are not discharged there (the discharge belongs to   *)
(* the continuation orders: the kills line and the identification bridge). *)
(* E2 relay: the match-enumeration datum face extracts with an Obj.magic; *)
(* the world-canonical Id-bool face (LW3P2Carrier tlw379_gap_empty_p202   *)
(* shape) carries the same 2452 witness and extracts magic-free.          *)
Definition tlw399_anchor_B_p381 :
  @Id bool true (Qeq_bool (lw391_wsum_unscaled p381 N1_381) (2452 # 1)%Q)
  := id_refl.

Print Assumptions tlw399_c2_lambda_lt1_cond.
Print Assumptions tlw399_c4_full_cond1.
Print Assumptions tlw399_anchor_B_p381.

From Stdlib Require Import Extraction.
Separate Extraction p381 N1_381.
