(* ========================================================================= *)
(* Module   : UpReqLogRDF                                                    *)
(* Mission. Statement faces of lrdf_req_minus_unfold,                       *)
(*            lrdf_inv_le_of_one_le_mul, lrdf_mult_opp_r and the same-domain *)
(*            block: strict-identity-2 recomposition, temperature KL swap   *)
(*            and 8-term collapse, differentiability of log, the l2e_*      *)
(*            family, the LogZ wall faces, the log-2 binary-point carrier.  *)
(* Dependencies. S01_BaseRing .. S15_TailFEPUp, UpRealLeB, G05_LogSmall,    *)
(*            UpReqLogCompD, UpReqAlgebra, UpReqSLM, UpReqRDF, UpReqLpoEquiv,*)
(*            UpReqEnvelopeDual, UpReqConstEnvelope, UpReqDyadicLog;        *)
(*            Stdlib List/QArith/ZArith/Arith/Lia/Lqa.                      *)
(* References. Carrier pinned to the global Real of the zero-argument       *)
(*            class RealInterfaceEnhancedSetoid (S07:8696); Q faces lifted  *)
(*            to QltT/QleT'/QeqT of S02.  LRDF log/nonneg premise slots are *)
(*            plain bound slots (sl_abs_nonneg/sl_log_le_linear/            *)
(*            sl_log_req_compat): class-implicit projections of             *)
(*            ReqNonnegPlain/ReqLogPlain are extraction erasure faces that  *)
(*            mix with the concrete carrier as Obj.magic; plain slots       *)
(*            extract as true data. ReqDiffPlain stays (extracts clean).    *)
(* Constructivity. All statement faces Set-carried; zero axioms/admits/     *)
(*            classical logic; Prop reasoning stays inside proof bodies     *)
(*            (lifts via Qlt_to_QltT/Qle_to_QleT'/qeq_imp_qeqT; the eq->le  *)
(*            arm is the inr branch of the S02 Or-carrier).  Every clause   *)
(*            closes Defined; vm_compute unused; no generic lemma consumed  *)
(*            bare on an extraction face (the identity-2, inv(1+t)-1 and    *)
(*            log-linear steps are rebuilt locally from clean algebra).     *)
(* Build. coqc -native-compiler no -q -Q <tree root> "" UpReqLogRDF.v       *)
(* ========================================================================= *)

(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S04_RealExpLogConv.
Require Import S05_AlignmentGRPO.
Require Import S06_DiffSamplingGibbs.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import S09_EntropyReal.
Require Import S10_KVQuantTrig.
Require Import S11_TP3B5.
Require Import S12_B5RecycleSF.
Require Import S13_NLiveAudit.
Require Import S14_B5BatchBlock.
Require Import S15_TailFEPUp.
Require Import UpRealLeB.
Require Import G05_LogSmall.
Require Import UpReqLogCompD.
Require Import UpReqAlgebra.
Require Import UpReqSLM.
Require Import UpReqRDF.
Require Import UpReqLpoEquiv.
Require Import UpReqEnvelopeDual.
Require Import UpReqConstEnvelope.
Require Import UpReqDyadicLog.
From Stdlib Require Import List.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround
               ZArith.ZArith Arith.Arith Bool.Bool Lia Lqa.
From Stdlib Require Import Setoid Morphisms.
Local Open Scope Q_scope.

(* Carrier pinning for Section 1 (the G05_LogSmall canonical scope; the six  *)
(* field names G05 does not re-export are bound here to their concrete      *)
(* real_* globals, exactly as in UpReqLogCompD).                            *)
Notation req_mult_compat := RealSetoid.real_eq_mult_compat_adapt.
Notation mult_assoc := real_mult_assoc.
Notation mult_one := real_mult_one.
Notation mult_zero := real_mult_zero.
Notation distrib := real_distrib.
Notation inv_pos_pos := real_inv_pos_pos.

(* ====================================================================== *)
(* Section 1: strict identity 2 recomposition faces                       *)
(* ====================================================================== *)

(* ====================================================================== *)
(* Part 0: permutation helpers (pure req algebra, zero supply premises)   *)
(* ====================================================================== *)

Section LogcAlg2.

(* P1: middle swap (a+b)+c = (a+c)+b *)
Lemma logc2_plus_swap_mid : forall a b c : R,
  req (plus (plus a b) c) (plus (plus a c) b).
Proof.
  intros a b c.
  apply (req_trans (plus (plus a b) c) (plus a (plus b c)) (plus (plus a c) b)).
  - exact (req_sym (plus a (plus b c)) (plus (plus a b) c) (plus_assoc a b c)).
  - apply (req_trans (plus a (plus b c)) (plus a (plus c b)) (plus (plus a c) b)).
    + apply (req_plus_compat a a (plus b c) (plus c b)).
      * apply req_refl.
      * exact (plus_comm b c).
    + exact (plus_assoc a c b).
Defined.

(* P2: four-term cross permutation ((a+b)+(c+d)) = ((a+c)+(b+d)) *)
Lemma logc2_plus_exchange : forall a b c d : R,
  req (plus (plus a b) (plus c d)) (plus (plus a c) (plus b d)).
Proof.
  intros a b c d.
  apply (req_trans (plus (plus a b) (plus c d))
                   (plus a (plus b (plus c d)))
                   (plus (plus a c) (plus b d))).
  - exact (req_sym (plus a (plus b (plus c d))) (plus (plus a b) (plus c d))
             (plus_assoc a b (plus c d))).
  - apply (req_trans (plus a (plus b (plus c d)))
                     (plus a (plus (plus b c) d))
                     (plus (plus a c) (plus b d))).
    + apply (req_plus_compat a a (plus b (plus c d)) (plus (plus b c) d)).
      * apply req_refl.
      * exact (plus_assoc b c d).
    + apply (req_trans (plus a (plus (plus b c) d))
                       (plus a (plus (plus c b) d))
                       (plus (plus a c) (plus b d))).
      * apply (req_plus_compat a a (plus (plus b c) d) (plus (plus c b) d)).
        -- apply req_refl.
        -- apply (req_plus_compat (plus b c) (plus c b) d d
                     (plus_comm b c) (req_refl d)).
      * apply (req_trans (plus a (plus (plus c b) d))
                         (plus a (plus c (plus b d)))
                         (plus (plus a c) (plus b d))).
        -- apply (req_plus_compat a a (plus (plus c b) d) (plus c (plus b d))).
           ++ apply req_refl.
           ++ exact (req_sym (plus c (plus b d)) (plus (plus c b) d)
                       (plus_assoc c b d)).
        -- exact (plus_assoc a c (plus b d)).
Defined.

(* P3: cancellation core (x-y)+(y-x) = 0 (the logZ double-cancellation core) *)
Lemma logc2_logpair_zero : forall x y : R,
  req (plus (plus x (opp y)) (plus y (opp x))) zero.
Proof.
  intros x y.
  apply (req_trans (plus (plus x (opp y)) (plus y (opp x)))
                   (plus x (plus (opp y) (plus y (opp x)))) zero).
  - exact (req_sym (plus x (plus (opp y) (plus y (opp x))))
             (plus (plus x (opp y)) (plus y (opp x)))
             (plus_assoc x (opp y) (plus y (opp x)))).
  - apply (req_trans (plus x (plus (opp y) (plus y (opp x))))
                     (plus x (opp x)) zero).
    + apply (req_plus_compat x x (plus (opp y) (plus y (opp x))) (opp x)).
      * apply req_refl.
      * apply (req_trans (plus (opp y) (plus y (opp x)))
                         (plus (plus (opp y) y) (opp x)) (opp x)).
        -- exact (plus_assoc (opp y) y (opp x)).
        -- apply (req_trans (plus (plus (opp y) y) (opp x))
                            (plus zero (opp x)) (opp x)).
           ++ apply (req_plus_compat (plus (opp y) y) zero (opp x) (opp x)).
              ** exact (req_trans (plus (opp y) y) (plus y (opp y)) zero
                                    (plus_comm (opp y) y) (plus_opp y)).
              ** apply req_refl.
           ++ exact (logd_req_plus_zero_l (opp x)).
    + exact (plus_opp x).
Defined.

End LogcAlg2.

(* ====================================================================== *)
(* Part 1: temperature section (premises colocated with the LogcTemp      *)
(* section of UpReqLogCompD, zero new ones)                               *)
(* ====================================================================== *)

Section LogcTemp2.
Variable S : Set.

Variable sumf : (S -> R) -> R.
Hypothesis tsum_ext :
  forall f g : S -> R, (forall s : S, req (f s) (g s)) -> req (sumf f) (sumf g).
Hypothesis tsum_add :
  forall f g : S -> R,
    req (sumf (fun s => plus (f s) (g s))) (plus (sumf f) (sumf g)).
Hypothesis tsum_linear :
  forall (a : R) (f : S -> R),
    req (sumf (fun s => mult a (f s))) (mult a (sumf f)).

Variable energy : S -> R.
Variable Z_temp : R -> R.
(* the req_Z_temp_spec premise (UpFirewallReq counterpart) *)
Hypothesis zt_spec : forall (t : R) (Ht : lt zero t),
  req (Z_temp t) (sumf (fun s => exp_neg (mult (inv_pos t Ht) (energy s)))).
(* the zt_pos premise, the product face of UpReqTempEntropy req_Z_temp_pos *)
Hypothesis zt_pos : forall (t : R) (Ht : lt zero t), lt zero (Z_temp t).
(* the B1/B2 supply premises (as in the LogcTemp section of UpReqLogCompD) *)
Hypothesis tsup_compat : forall (x y : R) (Hx : lt zero x) (Hy : lt zero y),
  req x y -> req (log x Hx) (log y Hy).
Hypothesis tsup_log_exp_neg : forall u : R,
  req (log (exp_neg u) (exp_neg_pos u)) (opp u).


Lemma logc2_opp_h_temp : forall (t : R) (Ht : lt zero t),
  req (opp (logc_t_h S sumf energy Z_temp zt_pos t Ht))
      (plus (opp (mult (inv_pos t Ht) (logc_t_et S sumf energy Z_temp zt_pos t Ht)))
            (opp (log (Z_temp t) (zt_pos t Ht)))).
Proof.
  intros t Ht.
  apply (req_trans (opp (logc_t_h S sumf energy Z_temp zt_pos t Ht))
                   (opp (plus (mult (inv_pos t Ht)
                                       (logc_t_et S sumf energy Z_temp zt_pos t Ht))
                              (log (Z_temp t) (zt_pos t Ht))))
                   (plus (opp (mult (inv_pos t Ht)
                                        (logc_t_et S sumf energy Z_temp zt_pos t Ht)))
                         (opp (log (Z_temp t) (zt_pos t Ht))))).
  - apply req_opp_compat.
    exact (logc_entropy_temp_explicit S sumf tsum_ext tsum_add tsum_linear
             energy Z_temp zt_spec zt_pos tsup_compat tsup_log_exp_neg t Ht).
  - exact (logc_opp_plus (mult (inv_pos t Ht)
                                 (logc_t_et S sumf energy Z_temp zt_pos t Ht))
            (log (Z_temp t) (zt_pos t Ht))).
Defined.

Lemma logc2_kl21_temp_swap :
  forall (t1 t2 : R) (Ht1 : lt zero t1) (Ht2 : lt zero t2),
  req (logc_t_kl S sumf energy Z_temp zt_pos t2 t1 Ht2 Ht1)
      (plus (plus (mult (inv_pos t1 Ht1)
                        (logc_t_et S sumf energy Z_temp zt_pos t2 Ht2))
                  (opp (mult (inv_pos t2 Ht2)
                             (logc_t_et S sumf energy Z_temp zt_pos t2 Ht2))))
            (plus (log (Z_temp t1) (zt_pos t1 Ht1))
                  (opp (log (Z_temp t2) (zt_pos t2 Ht2))))).
Proof.
  intros t1 t2 Ht1 Ht2.
  set (A := inv_pos t1 Ht1).
  set (B := inv_pos t2 Ht2).
  set (E2 := logc_t_et S sumf energy Z_temp zt_pos t2 Ht2).
  set (L1 := log (Z_temp t1) (zt_pos t1 Ht1)).
  set (L2 := log (Z_temp t2) (zt_pos t2 Ht2)).
  set (Hh2 := logc_t_h S sumf energy Z_temp zt_pos t2 Ht2).
  apply (req_trans (logc_t_kl S sumf energy Z_temp zt_pos t2 t1 Ht2 Ht1)
                   (plus (plus (opp Hh2) (mult A E2)) L1)
                   (plus (plus (mult A E2) (opp (mult B E2)))
                         (plus L1 (opp L2)))).
  - exact (logc_relative_entropy_temp_decomp S sumf tsum_ext tsum_add tsum_linear
              energy Z_temp zt_spec zt_pos tsup_compat tsup_log_exp_neg
              t1 Ht1 t2 Ht2).
  - apply (req_trans (plus (plus (opp Hh2) (mult A E2)) L1)
                     (plus (plus (plus (opp (mult B E2)) (opp L2)) (mult A E2)) L1)
                     (plus (plus (mult A E2) (opp (mult B E2)))
                           (plus L1 (opp L2)))).
    + apply (req_plus_compat (plus (opp Hh2) (mult A E2))
                (plus (plus (opp (mult B E2)) (opp L2)) (mult A E2)) L1 L1).
      * apply (req_plus_compat (opp Hh2) (plus (opp (mult B E2)) (opp L2))
                  (mult A E2) (mult A E2)).
        -- exact (logc2_opp_h_temp t2 Ht2).
        -- apply req_refl.
      * apply req_refl.
    + apply (req_trans (plus (plus (plus (opp (mult B E2)) (opp L2)) (mult A E2)) L1)
                       (plus (plus (plus (opp (mult B E2)) (mult A E2)) (opp L2)) L1)
                       (plus (plus (mult A E2) (opp (mult B E2)))
                             (plus L1 (opp L2)))).
      * apply (req_plus_compat (plus (plus (opp (mult B E2)) (opp L2)) (mult A E2))
                  (plus (plus (opp (mult B E2)) (mult A E2)) (opp L2)) L1 L1).
        -- exact (logc2_plus_swap_mid (opp (mult B E2)) (opp L2) (mult A E2)).
        -- apply req_refl.
      * apply (req_trans (plus (plus (plus (opp (mult B E2)) (mult A E2)) (opp L2)) L1)
                         (plus (plus (opp (mult B E2)) (mult A E2)) (plus (opp L2) L1))
                         (plus (plus (mult A E2) (opp (mult B E2)))
                               (plus L1 (opp L2)))).
        -- exact (req_sym (plus (plus (opp (mult B E2)) (mult A E2))
                                   (plus (opp L2) L1))
                             (plus (plus (plus (opp (mult B E2)) (mult A E2))
                                        (opp L2)) L1)
                             (plus_assoc (plus (opp (mult B E2)) (mult A E2))
                               (opp L2) L1)).
        -- apply (req_trans (plus (plus (opp (mult B E2)) (mult A E2))
                                   (plus (opp L2) L1))
                            (plus (plus (mult A E2) (opp (mult B E2)))
                                  (plus (opp L2) L1))
                            (plus (plus (mult A E2) (opp (mult B E2)))
                                  (plus L1 (opp L2)))).
           ++ apply (req_plus_compat (plus (opp (mult B E2)) (mult A E2))
                        (plus (mult A E2) (opp (mult B E2)))
                        (plus (opp L2) L1) (plus (opp L2) L1)).
              ** exact (plus_comm (opp (mult B E2)) (mult A E2)).
              ** apply req_refl.
           ++ apply (req_plus_compat (plus (mult A E2) (opp (mult B E2)))
                        (plus (mult A E2) (opp (mult B E2)))
                        (plus (opp L2) L1) (plus L1 (opp L2))).
              ** apply req_refl.
              ** exact (plus_comm (opp L2) L1).
Defined.

Lemma logc2_kl12_temp_swap :
  forall (t1 t2 : R) (Ht1 : lt zero t1) (Ht2 : lt zero t2),
  req (logc_t_kl S sumf energy Z_temp zt_pos t1 t2 Ht1 Ht2)
      (plus (plus (mult (inv_pos t2 Ht2)
                        (logc_t_et S sumf energy Z_temp zt_pos t1 Ht1))
                  (opp (mult (inv_pos t1 Ht1)
                             (logc_t_et S sumf energy Z_temp zt_pos t1 Ht1))))
            (plus (log (Z_temp t2) (zt_pos t2 Ht2))
                  (opp (log (Z_temp t1) (zt_pos t1 Ht1))))).
Proof.
  intros t1 t2 Ht1 Ht2.
  set (A := inv_pos t1 Ht1).
  set (B := inv_pos t2 Ht2).
  set (E1 := logc_t_et S sumf energy Z_temp zt_pos t1 Ht1).
  set (L1 := log (Z_temp t1) (zt_pos t1 Ht1)).
  set (L2 := log (Z_temp t2) (zt_pos t2 Ht2)).
  set (Hh1 := logc_t_h S sumf energy Z_temp zt_pos t1 Ht1).
  apply (req_trans (logc_t_kl S sumf energy Z_temp zt_pos t1 t2 Ht1 Ht2)
                   (plus (plus (opp Hh1) (mult B E1)) L2)
                   (plus (plus (mult B E1) (opp (mult A E1)))
                         (plus L2 (opp L1)))).
  - exact (logc_relative_entropy_temp_decomp S sumf tsum_ext tsum_add tsum_linear
              energy Z_temp zt_spec zt_pos tsup_compat tsup_log_exp_neg
              t2 Ht2 t1 Ht1).
  - apply (req_trans (plus (plus (opp Hh1) (mult B E1)) L2)
                     (plus (plus (plus (opp (mult A E1)) (opp L1)) (mult B E1)) L2)
                     (plus (plus (mult B E1) (opp (mult A E1)))
                           (plus L2 (opp L1)))).
    + apply (req_plus_compat (plus (opp Hh1) (mult B E1))
                (plus (plus (opp (mult A E1)) (opp L1)) (mult B E1)) L2 L2).
      * apply (req_plus_compat (opp Hh1) (plus (opp (mult A E1)) (opp L1))
                  (mult B E1) (mult B E1)).
        -- exact (logc2_opp_h_temp t1 Ht1).
        -- apply req_refl.
      * apply req_refl.
    + apply (req_trans (plus (plus (plus (opp (mult A E1)) (opp L1)) (mult B E1)) L2)
                       (plus (plus (plus (opp (mult A E1)) (mult B E1)) (opp L1)) L2)
                       (plus (plus (mult B E1) (opp (mult A E1)))
                             (plus L2 (opp L1)))).
      * apply (req_plus_compat (plus (plus (opp (mult A E1)) (opp L1)) (mult B E1))
                  (plus (plus (opp (mult A E1)) (mult B E1)) (opp L1)) L2 L2).
        -- exact (logc2_plus_swap_mid (opp (mult A E1)) (opp L1) (mult B E1)).
        -- apply req_refl.
      * apply (req_trans (plus (plus (plus (opp (mult A E1)) (mult B E1)) (opp L1)) L2)
                         (plus (plus (opp (mult A E1)) (mult B E1)) (plus (opp L1) L2))
                         (plus (plus (mult B E1) (opp (mult A E1)))
                               (plus L2 (opp L1)))).
        -- exact (req_sym (plus (plus (opp (mult A E1)) (mult B E1))
                                   (plus (opp L1) L2))
                             (plus (plus (plus (opp (mult A E1)) (mult B E1))
                                        (opp L1)) L2)
                             (plus_assoc (plus (opp (mult A E1)) (mult B E1))
                               (opp L1) L2)).
        -- apply (req_trans (plus (plus (opp (mult A E1)) (mult B E1))
                                   (plus (opp L1) L2))
                            (plus (plus (mult B E1) (opp (mult A E1)))
                                  (plus (opp L1) L2))
                            (plus (plus (mult B E1) (opp (mult A E1)))
                                  (plus L2 (opp L1)))).
           ++ apply (req_plus_compat (plus (opp (mult A E1)) (mult B E1))
                        (plus (mult B E1) (opp (mult A E1)))
                        (plus (opp L1) L2) (plus (opp L1) L2)).
              ** exact (plus_comm (opp (mult A E1)) (mult B E1)).
              ** apply req_refl.
           ++ apply (req_plus_compat (plus (mult B E1) (opp (mult A E1)))
                        (plus (mult B E1) (opp (mult A E1)))
                        (plus (opp L1) L2) (plus L2 (opp L1))).
              ** apply req_refl.
              ** exact (plus_comm (opp L1) L2).
Defined.

(* KL(t2||t1)+KL(t1||t2) = (1/t1-1/t2)*(E2-E1): the strict identity 2.     *)
(* req_minus is transparent; the chain unfolds it to plus/opp form and      *)
(* collapses the 8-term permutation through the logZ double cancellation    *)
(* and distributivity.                                                     *)
Lemma logc_temp_strict_ident2 :
  forall (t1 t2 : R) (Ht1 : lt zero t1) (Ht2 : lt zero t2),
  req (plus (logc_t_kl S sumf energy Z_temp zt_pos t2 t1 Ht2 Ht1)
            (logc_t_kl S sumf energy Z_temp zt_pos t1 t2 Ht1 Ht2))
      (mult (req_minus (inv_pos t1 Ht1) (inv_pos t2 Ht2))
            (req_minus (logc_t_et S sumf energy Z_temp zt_pos t2 Ht2)
                       (logc_t_et S sumf energy Z_temp zt_pos t1 Ht1))).
Proof.
  intros t1 t2 Ht1 Ht2.
  unfold req_minus.
  set (A := inv_pos t1 Ht1).
  set (B := inv_pos t2 Ht2).
  set (E1 := logc_t_et S sumf energy Z_temp zt_pos t1 Ht1).
  set (E2 := logc_t_et S sumf energy Z_temp zt_pos t2 Ht2).
  set (L1 := log (Z_temp t1) (zt_pos t1 Ht1)).
  set (L2 := log (Z_temp t2) (zt_pos t2 Ht2)).
  (* main chain: KL sum to the 4-term scaled form, then X*(E2-E1) with        *)
  (* X = 1/t1 - 1/t2                                                        *)
  apply (req_trans (plus (logc_t_kl S sumf energy Z_temp zt_pos t2 t1 Ht2 Ht1)
                         (logc_t_kl S sumf energy Z_temp zt_pos t1 t2 Ht1 Ht2))
                   (plus (plus (mult A E2) (opp (mult B E2)))
                         (plus (mult B E1) (opp (mult A E1))))
                   (mult (plus A (opp B)) (plus E2 (opp E1)))).
  - (* 8-term permutation collapse: side-by-side wings, logZ double          *)
    (* cancellation, 4-term scaled form                                      *)
    apply (req_trans (plus (logc_t_kl S sumf energy Z_temp zt_pos t2 t1 Ht2 Ht1)
                           (logc_t_kl S sumf energy Z_temp zt_pos t1 t2 Ht1 Ht2))
                     (plus (plus (plus (mult A E2) (opp (mult B E2)))
                                 (plus L1 (opp L2)))
                           (plus (plus (mult B E1) (opp (mult A E1)))
                                 (plus L2 (opp L1))))
                     (plus (plus (mult A E2) (opp (mult B E2)))
                           (plus (mult B E1) (opp (mult A E1))))).
    + apply (req_plus_compat (logc_t_kl S sumf energy Z_temp zt_pos t2 t1 Ht2 Ht1)
               (plus (plus (mult A E2) (opp (mult B E2))) (plus L1 (opp L2)))
               (logc_t_kl S sumf energy Z_temp zt_pos t1 t2 Ht1 Ht2)
               (plus (plus (mult B E1) (opp (mult A E1))) (plus L2 (opp L1)))).
      * exact (logc2_kl21_temp_swap t1 t2 Ht1 Ht2).
      * exact (logc2_kl12_temp_swap t1 t2 Ht1 Ht2).
    + apply (req_trans (plus (plus (plus (mult A E2) (opp (mult B E2)))
                                   (plus L1 (opp L2)))
                             (plus (plus (mult B E1) (opp (mult A E1)))
                                   (plus L2 (opp L1))))
                       (plus (plus (plus (mult A E2) (opp (mult B E2)))
                                   (plus (mult B E1) (opp (mult A E1))))
                             (plus (plus L1 (opp L2)) (plus L2 (opp L1))))
                       (plus (plus (mult A E2) (opp (mult B E2)))
                             (plus (mult B E1) (opp (mult A E1))))).
      * exact (logc2_plus_exchange (plus (mult A E2) (opp (mult B E2)))
                     (plus L1 (opp L2))
                     (plus (mult B E1) (opp (mult A E1)))
                     (plus L2 (opp L1))).
      * apply (req_trans (plus (plus (plus (mult A E2) (opp (mult B E2)))
                                       (plus (mult B E1) (opp (mult A E1))))
                                 (plus (plus L1 (opp L2)) (plus L2 (opp L1))))
                         (plus (plus (plus (mult A E2) (opp (mult B E2)))
                                     (plus (mult B E1) (opp (mult A E1))))
                               zero)
                         (plus (plus (mult A E2) (opp (mult B E2)))
                               (plus (mult B E1) (opp (mult A E1))))).
        -- apply (req_plus_compat
                     (plus (plus (mult A E2) (opp (mult B E2)))
                           (plus (mult B E1) (opp (mult A E1))))
                     (plus (plus (mult A E2) (opp (mult B E2)))
                           (plus (mult B E1) (opp (mult A E1))))
                     (plus (plus L1 (opp L2)) (plus L2 (opp L1))) zero).
           ++ apply req_refl.
           ++ exact (logc2_logpair_zero L1 L2).
        -- exact (plus_zero (plus (plus (mult A E2) (opp (mult B E2)))
                    (plus (mult B E1) (opp (mult A E1))))).
  - (* distributivity: X*(E2-E1) = X*E2 + X*(-E1) = the 4-term form          *)
    apply req_sym.
    assert (HXE : forall E : R,
              req (mult (plus A (opp B)) E) (plus (mult A E) (opp (mult B E)))).
    { intro E.
      apply (req_trans (mult (plus A (opp B)) E)
                       (mult E (plus A (opp B)))
                       (plus (mult A E) (opp (mult B E)))).
      - exact (mult_comm (plus A (opp B)) E).
      - apply (req_trans (mult E (plus A (opp B)))
                         (plus (mult E A) (mult E (opp B)))
                         (plus (mult A E) (opp (mult B E)))).
        + exact (distrib E A (opp B)).
        + apply (req_plus_compat (mult E A) (mult A E)
                    (mult E (opp B)) (opp (mult B E))).
          * exact (mult_comm E A).
          * apply (req_trans (mult E (opp B)) (opp (mult E B))
                     (opp (mult B E))).
            -- exact (logc_mult_opp_l E B).
            -- apply req_opp_compat. exact (mult_comm E B). }
    apply (req_trans (mult (plus A (opp B)) (plus E2 (opp E1)))
                     (plus (mult (plus A (opp B)) E2)
                           (mult (plus A (opp B)) (opp E1)))
                     (plus (plus (mult A E2) (opp (mult B E2)))
                           (plus (mult B E1) (opp (mult A E1))))).
    + exact (distrib (plus A (opp B)) E2 (opp E1)).
    + apply (req_plus_compat (mult (plus A (opp B)) E2)
               (plus (mult A E2) (opp (mult B E2)))
               (mult (plus A (opp B)) (opp E1))
               (plus (mult B E1) (opp (mult A E1)))).
      * exact (HXE E2).
      * apply (req_trans (mult (plus A (opp B)) (opp E1))
                         (opp (mult (plus A (opp B)) E1))
                         (plus (mult B E1) (opp (mult A E1)))).
        -- exact (logc_mult_opp_l (plus A (opp B)) E1).
        -- apply (req_trans (opp (mult (plus A (opp B)) E1))
                            (opp (plus (mult A E1) (opp (mult B E1))))
                            (plus (mult B E1) (opp (mult A E1)))).
           ++ apply req_opp_compat. exact (HXE E1).
           ++ apply (req_trans (opp (plus (mult A E1) (opp (mult B E1))))
                               (plus (opp (mult A E1)) (opp (opp (mult B E1))))
                               (plus (mult B E1) (opp (mult A E1)))).
              ** exact (logc_opp_plus (mult A E1) (opp (mult B E1))).
              ** apply (req_trans (plus (opp (mult A E1)) (opp (opp (mult B E1))))
                                  (plus (mult B E1) (opp (mult A E1)))
                                  (plus (mult B E1) (opp (mult A E1)))).
                 --- apply (req_trans (plus (opp (mult A E1)) (opp (opp (mult B E1))))
                                      (plus (opp (mult A E1)) (mult B E1))
                                      (plus (mult B E1) (opp (mult A E1)))).
                     +++ apply (req_plus_compat (opp (mult A E1)) (opp (mult A E1))
                                   (opp (opp (mult B E1))) (mult B E1)).
                         *** apply req_refl.
                         *** exact (logd_req_opp_opp (mult B E1)).
                     +++ exact (plus_comm (opp (mult A E1)) (mult B E1)).
                 --- apply req_refl.
Defined.

End LogcTemp2.

(* ====================================================================== *)
(* Section 2: the LRDF statement faces                                    *)
(* ====================================================================== *)
(* Carrier pinning for this section on (the UpReqRDF pattern): the        *)
(* interface class is a zero-argument Class in this tree and the relation *)
(* fields are bound by Notation to the concrete S02 shapes                *)
(* [real_eq]/[real_lt]/[real_le]; the operation fields resolve through the *)
(* global instance.                                                       *)
Import RealInterfaceEnhancedMod.
Notation R := Real.
Notation req := real_eq.
Notation lt := real_lt.
Notation le := real_le.

(* ====================================================================== *)
(* Part 0: section premise group (three declared plain slots S1-S3, plus  *)
(* the log/nonneg premise slots in plain bound form: the class-implicit   *)
(* projections of ReqNonnegPlain/ReqLogPlain are erasure faces at         *)
(* extraction and mix with the concrete carrier as Obj.magic rewrites,    *)
(* while the same statements as plain bound slots extract as true data    *)
(* (the UpReqRDF ConcMixSelFeed pattern)                                  *)
(* ====================================================================== *)

Section LRDF.

Context {RDP : ReqDiffPlain}.
Hypothesis sl_abs_nonneg : forall a : R, le zero (abs a).
Hypothesis sl_log_le_linear : forall (x : R) (Hx : lt zero x),
  le (log x Hx) (req_minus x one).
Hypothesis sl_log_req_compat : forall (x y : R) (Hx : lt zero x) (Hy : lt zero y),
  req x y -> req (log x Hx) (log y Hy).

(* S1: |a| < c implies 0 < c + a (the real_abs_lt_lower argument form,     *)
(* positive-sum shape)                                                      *)
Hypothesis lrdf_abs_lower_pos :
  forall (a c : R), lt (abs a) c -> lt zero (plus c a).

(* S2: u <= w and -u <= w imply |u| <= w (the real_abs_le_quad_eps core in  *)
(* req argument form)                                                      *)
Hypothesis lrdf_abs_le_intro :
  forall (u w : R), le u w -> le (opp u) w -> le (abs u) w.

(* S3a: 0 <= t^2 (the Qsquare_nonneg pointwise fact in req argument form) *)
Hypothesis lrdf_sq_nonneg : forall t : R, le zero (mult t t).

(* S3b: t^2 <= |t|^2 (the q_sq_abs fact in req argument form)             *)
Hypothesis lrdf_sq_le_abs_sq : forall t : R,
  le (mult t t) (mult (abs t) (abs t)).

(* ====================================================================== *)
(* Part 0.5: pure interface helpers (zero argument slots; the ring,      *)
(* order and inv machinery)                                               *)
(* ====================================================================== *)

(* 0.0: the req_minus unfolding machine (req_minus is transparent; used    *)
(* at explicit reshaping positions)                                       *)
Lemma lrdf_req_minus_unfold : forall a b : R,
  req (req_minus a b) (plus a (opp b)).
Proof.
  intros a b.
  exact (req_refl (plus a (opp b))).
Defined.

(* 0.1: 1 <= c*w implies inv c <= w (the inv scaling machine)             *)
Lemma lrdf_inv_le_of_one_le_mul : forall (c w : R) (Hc : lt zero c),
  le one (mult c w) -> le (inv_pos c Hc) w.
Proof.
  intros c w Hc Hle.
  apply (le_id_l (inv_pos c Hc) (mult one (inv_pos c Hc)) w
           (req_trans (inv_pos c Hc) (mult (inv_pos c Hc) one)
                      (mult one (inv_pos c Hc))
                      (req_sym (mult (inv_pos c Hc) one) (inv_pos c Hc)
                         (mult_one (inv_pos c Hc)))
                      (mult_comm (inv_pos c Hc) one))).
  apply (le_id_r (mult one (inv_pos c Hc)) (mult (mult c w) (inv_pos c Hc)) w).
  - exact (req_trans (mult (mult c w) (inv_pos c Hc))
                     (mult c (mult w (inv_pos c Hc)))
                     w
                     (req_sym (mult c (mult w (inv_pos c Hc)))
                              (mult (mult c w) (inv_pos c Hc))
                              (mult_assoc c w (inv_pos c Hc)))
                     (req_trans (mult c (mult w (inv_pos c Hc)))
                                (mult c (mult (inv_pos c Hc) w))
                                w
                                (req_mult_compat c c (mult w (inv_pos c Hc))
                                                   (mult (inv_pos c Hc) w)
                                                   (req_refl c) (mult_comm w (inv_pos c Hc)))
                                (req_trans (mult c (mult (inv_pos c Hc) w))
                                           (mult (mult c (inv_pos c Hc)) w)
                                           w
                                           (mult_assoc c (inv_pos c Hc) w)
                                           (req_trans (mult (mult c (inv_pos c Hc)) w)
                                                      (mult one w)
                                                      w
                                                      (req_mult_compat (mult c (inv_pos c Hc)) one w w
                                                         (inv_pos_correct c Hc) (req_refl w))
                                                      (req_trans (mult one w) (mult w one) w
                                                                 (mult_comm one w) (mult_one w)))))).
  - exact (le_mult_compat one (mult c w) (inv_pos c Hc) (inv_pos_pos c Hc) Hle).
Defined.

(* 0.2: a*(opp b) = opp (a*b) (opp out of distributivity; an independent   *)
(* rebuild of the A2 shape of UpReqLogCompD)                              *)
Lemma lrdf_mult_opp_r : forall a b : R, req (mult a (opp b)) (opp (mult a b)).
Proof.
  intros a b.
  apply (req_add_cancel_l (mult a (opp b)) (mult a b) (opp (mult a b))).
  apply (req_trans (plus (mult a (opp b)) (mult a b))
                   zero
                   (plus (opp (mult a b)) (mult a b))).
  - apply (req_trans (plus (mult a (opp b)) (mult a b))
                     (mult a (plus (opp b) b))
                     zero).
    + exact (req_sym (mult a (plus (opp b) b))
                     (plus (mult a (opp b)) (mult a b))
                     (distrib a (opp b) b)).
    + apply (req_trans (mult a (plus (opp b) b)) (mult a zero) zero).
      * exact (req_mult_compat a a (plus (opp b) b) zero (req_refl a)
                 (req_trans (plus (opp b) b) (plus b (opp b)) zero
                            (plus_comm (opp b) b) (plus_opp b))).
      * exact (mult_zero a).
  - exact (req_sym (plus (opp (mult a b)) (mult a b)) zero
             (req_trans (plus (opp (mult a b)) (mult a b))
                        (plus (mult a b) (opp (mult a b))) zero
                        (plus_comm (opp (mult a b)) (mult a b)) (plus_opp (mult a b)))).
Defined.

(* 0.3: (u + w) - u = w (right cancellation)                              *)
Lemma lrdf_cancel_r : forall u w : R, req (plus (plus u w) (opp u)) w.
Proof.
  intros u w.
  apply (req_trans (plus (plus u w) (opp u)) (plus (plus w u) (opp u)) w).
  - exact (req_plus_compat (plus u w) (plus w u) (opp u) (opp u)
              (plus_comm u w) (req_refl (opp u))).
  - apply (req_trans (plus (plus w u) (opp u)) (plus w (plus u (opp u))) w).
    + exact (req_sym (plus w (plus u (opp u))) (plus (plus w u) (opp u))
               (plus_assoc w u (opp u))).
    + apply (req_trans (plus w (plus u (opp u))) (plus w zero) w).
      * exact (req_plus_compat w w (plus u (opp u)) zero (req_refl w) (plus_opp u)).
      * exact (plus_zero w).
Defined.

(* 0.4: (opp u) + (u + w) = w (left opp cancellation)                     *)
Lemma lrdf_cancel_l_opp : forall u w : R, req (plus (opp u) (plus u w)) w.
Proof.
  intros u w.
  apply (req_trans (plus (opp u) (plus u w)) (plus (plus (opp u) u) w) w).
  - exact (plus_assoc (opp u) u w).
  - apply (req_trans (plus (plus (opp u) u) w) (plus zero w) w).
    + exact (req_plus_compat (plus (opp u) u) zero w w
               (req_trans (plus (opp u) u) (plus u (opp u)) zero
                          (plus_comm (opp u) u) (plus_opp u))
               (req_refl w)).
    + exact (req_trans (plus zero w) (plus w zero) w (plus_comm zero w) (plus_zero w)).
Defined.

(* 0.5: |a * inv x| = |a| * inv x (x > 0; abs_mult + abs_pos)             *)
Lemma lrdf_t_abs_eq : forall (x a : R) (Hx : lt zero x),
  req (abs (mult a (inv_pos x Hx))) (mult (abs a) (inv_pos x Hx)).
Proof.
  intros x a Hx.
  apply (req_trans (abs (mult a (inv_pos x Hx)))
                   (mult (abs a) (abs (inv_pos x Hx)))
                   (mult (abs a) (inv_pos x Hx))).
  - exact (abs_mult a (inv_pos x Hx)).
  - exact (req_mult_compat (abs a) (abs a) (abs (inv_pos x Hx)) (inv_pos x Hx)
             (req_refl (abs a)) (abs_pos (inv_pos x Hx) (inv_pos_pos x Hx))).
Defined.

(* 0.6: |a| < b*x implies |a * inv x| < b (x > 0; the t-shrink machine,    *)
(* one lemma used twice)                                                  *)
Lemma lrdf_t_lt_of : forall (x a b : R) (Hx : lt zero x),
  lt (abs a) (mult b x) -> lt (abs (mult a (inv_pos x Hx))) b.
Proof.
  intros x a b Hx Hlt.
  apply (lt_id_l (abs (mult a (inv_pos x Hx))) (mult (abs a) (inv_pos x Hx)) b
            (lrdf_t_abs_eq x a Hx)).
  apply (lt_id_r (mult (abs a) (inv_pos x Hx)) (mult (mult b x) (inv_pos x Hx)) b).
  - exact (req_trans (mult (mult b x) (inv_pos x Hx))
                     (mult b (mult x (inv_pos x Hx)))
                     b
                     (req_sym (mult b (mult x (inv_pos x Hx)))
                              (mult (mult b x) (inv_pos x Hx))
                              (mult_assoc b x (inv_pos x Hx)))
                     (req_trans (mult b (mult x (inv_pos x Hx)))
                                (mult b one)
                                b
                                (req_mult_compat b b (mult x (inv_pos x Hx)) one
                                   (req_refl b) (inv_pos_correct x Hx))
                                (mult_one b))).
  - exact (lt_mult_compat (abs a) (mult b x) (inv_pos x Hx) (inv_pos_pos x Hx) Hlt).
Defined.

(* 0.7: reshaping A = tt + B: tt = A + B implies opp A = (opp tt) + B      *)
(* (the error-splitting machine)                                          *)
Lemma lrdf_opp_split_eq : forall (A B tt : R),
  req tt (plus A B) -> req (opp A) (plus (opp tt) B).
Proof.
  intros A B tt H.
  apply (req_trans (opp A) (plus (opp A) (plus (opp B) B)) (plus (opp tt) B)).
  - apply (req_sym (plus (opp A) (plus (opp B) B)) (opp A)).
    apply (req_trans (plus (opp A) (plus (opp B) B)) (plus (opp A) zero) (opp A)).
    + exact (req_plus_compat (opp A) (opp A) (plus (opp B) B) zero
               (req_refl (opp A))
               (req_trans (plus (opp B) B) (plus B (opp B)) zero
                          (plus_comm (opp B) B) (plus_opp B))).
    + exact (plus_zero (opp A)).
  - apply (req_trans (plus (opp A) (plus (opp B) B))
                     (plus (plus (opp A) (opp B)) B)
                     (plus (opp tt) B)).
    + exact (plus_assoc (opp A) (opp B) B).
    + apply (req_plus_compat (plus (opp A) (opp B)) (opp tt) B B
               (req_sym (opp tt) (plus (opp A) (opp B))
                  (req_trans (opp tt) (opp (plus A B))
                             (plus (opp A) (opp B))
                             (req_opp_compat tt (plus A B) H)
                             (req_opp_plus A B)))
               (req_refl B)).
Defined.

(* 0.8: x + h = x*(1 + h * inv x) (x > 0; the composite re-anchoring       *)
(* master identity)                                                       *)
Lemma lrdf_xh_eq : forall (x h : R) (Hx : lt zero x),
  req (plus x h) (mult x (plus one (mult h (inv_pos x Hx)))).
Proof.
  intros x h Hx.
  apply (req_sym (mult x (plus one (mult h (inv_pos x Hx)))) (plus x h)).
  apply (req_trans (mult x (plus one (mult h (inv_pos x Hx))))
                   (plus (mult x one) (mult x (mult h (inv_pos x Hx))))
                   (plus x h)).
  - exact (distrib x one (mult h (inv_pos x Hx))).
  - apply (req_trans (plus (mult x one) (mult x (mult h (inv_pos x Hx))))
                     (plus x (mult h (mult x (inv_pos x Hx))))
                     (plus x h)).
    + exact (req_plus_compat (mult x one) x (mult x (mult h (inv_pos x Hx)))
               (mult h (mult x (inv_pos x Hx)))
               (mult_one x)
               (req_trans (mult x (mult h (inv_pos x Hx)))
                          (mult (mult h x) (inv_pos x Hx))
                          (mult h (mult x (inv_pos x Hx)))
                          (req_trans (mult x (mult h (inv_pos x Hx)))
                                     (mult (mult x h) (inv_pos x Hx))
                                     (mult (mult h x) (inv_pos x Hx))
                                     (mult_assoc x h (inv_pos x Hx))
                                     (req_mult_compat (mult x h) (mult h x)
                                        (inv_pos x Hx) (inv_pos x Hx)
                                        (mult_comm x h) (req_refl (inv_pos x Hx))))
                          (req_sym (mult h (mult x (inv_pos x Hx)))
                                   (mult (mult h x) (inv_pos x Hx))
                                   (mult_assoc h x (inv_pos x Hx))))).
    + apply (req_plus_compat x x (mult h (mult x (inv_pos x Hx))) h
               (req_refl x)
               (req_trans (mult h (mult x (inv_pos x Hx))) (mult h one) h
                          (req_mult_compat h h (mult x (inv_pos x Hx)) one
                             (req_refl h) (inv_pos_correct x Hx))
                          (mult_one h))).
Defined.

(* 0.9: A = s + (A - s) (the minus splitting)                             *)
Lemma lrdf_plus_minus : forall (A s : R),
  req A (plus s (req_minus A s)).
Proof.
  intros A s.
  apply (req_trans A (plus (req_minus A s) s) (plus s (req_minus A s))).
  - exact (req_rdf_minus_pair A s).
  - exact (plus_comm (req_minus A s) s).
Defined.

(* 0.10: s + u = s*(1 + u * inv s) (the generalization of s*inv = 1, the   *)
(* re-anchoring master identity)                                          *)
Lemma lrdf_s_plus_eq : forall (s uu inv : R) (Hc : req (mult s inv) one),
  req (plus s uu) (mult s (plus one (mult uu inv))).
Proof.
  intros s uu inv Hc.
  apply (req_sym (mult s (plus one (mult uu inv))) (plus s uu)).
  apply (req_trans (mult s (plus one (mult uu inv)))
                   (plus (mult s one) (mult s (mult uu inv)))
                   (plus s uu)).
  - exact (distrib s one (mult uu inv)).
  - apply (req_trans (plus (mult s one) (mult s (mult uu inv)))
                     (plus s (mult uu (mult s inv)))
                     (plus s uu)).
    + exact (req_plus_compat (mult s one) s (mult s (mult uu inv))
               (mult uu (mult s inv))
               (mult_one s)
               (req_trans (mult s (mult uu inv))
                          (mult (mult s uu) inv)
                          (mult uu (mult s inv))
                          (mult_assoc s uu inv)
                          (req_trans (mult (mult s uu) inv)
                                     (mult (mult uu s) inv)
                                     (mult uu (mult s inv))
                                     (req_mult_compat (mult s uu) (mult uu s)
                                        inv inv (mult_comm s uu) (req_refl inv))
                                     (req_sym (mult uu (mult s inv))
                                              (mult (mult uu s) inv)
                                              (mult_assoc uu s inv))))).
    + exact (req_plus_compat s s (mult uu (mult s inv)) uu
               (req_refl s)
               (req_trans (mult uu (mult s inv)) (mult uu one) uu
                          (req_mult_compat uu uu (mult s inv) one
                             (req_refl uu) Hc)
                          (mult_one uu))).
Defined.

(* 0.11: (a*b)*inv = a (cancellation through b*inv = 1)                   *)
Lemma lrdf_mul_inv_one : forall (a b inv : R) (Hb : req (mult b inv) one),
  req (mult (mult a b) inv) a.
Proof.
  intros a b inv Hb.
  apply (req_trans (mult (mult a b) inv) (mult a (mult b inv)) a).
  - exact (req_sym (mult a (mult b inv)) (mult (mult a b) inv) (mult_assoc a b inv)).
  - apply (req_trans (mult a (mult b inv)) (mult a one) a).
    + exact (req_mult_compat a a (mult b inv) one (req_refl a) Hb).
    + exact (mult_one a).
Defined.

(* 0.11b: (a*b)*inv = (a*inv)*b (the double swap with a shared factor)    *)
Lemma lrdf_mul_h_inv : forall a b inv : R,
  req (mult (mult a b) inv) (mult (mult a inv) b).
Proof.
  intros a b inv.
  exact (req_trans (mult (mult a b) inv) (mult a (mult b inv))
                   (mult (mult a inv) b)
                   (req_sym (mult a (mult b inv)) (mult (mult a b) inv)
                            (mult_assoc a b inv))
                   (req_trans (mult a (mult b inv)) (mult a (mult inv b))
                              (mult (mult a inv) b)
                              (req_mult_compat a a (mult b inv) (mult inv b)
                                 (req_refl a) (mult_comm b inv))
                              (mult_assoc a inv b))).
Defined.

(* ====================================================================== *)

(* 1.1: ring identity 1 - inv(1+t) = t * inv(1+t) (composed after the      *)
(* real_succ_minus_one and real_inv_minus_one_opp_noHt inner forms)        *)
Lemma lrdf_inner_one_opp_inv : forall (t : R) (Hs : lt zero (plus one t)),
  req (plus one (opp (inv_pos (plus one t) Hs)))
      (mult (plus (plus one t) (opp one)) (inv_pos (plus one t) Hs)).
Proof.
  intros t Hs.
  apply (req_trans (plus one (opp (inv_pos (plus one t) Hs)))
                   (plus (mult (plus one t) (inv_pos (plus one t) Hs))
                         (opp (mult (inv_pos (plus one t) Hs) one)))
                   (mult (plus (plus one t) (opp one)) (inv_pos (plus one t) Hs))).
  - exact (req_plus_compat one (mult (plus one t) (inv_pos (plus one t) Hs))
              (opp (inv_pos (plus one t) Hs))
              (opp (mult (inv_pos (plus one t) Hs) one))
              (req_sym (mult (plus one t) (inv_pos (plus one t) Hs)) one
                 (inv_pos_correct (plus one t) Hs))
              (req_opp_compat (inv_pos (plus one t) Hs)
                 (mult (inv_pos (plus one t) Hs) one)
                 (req_sym (mult (inv_pos (plus one t) Hs) one)
                          (inv_pos (plus one t) Hs)
                          (mult_one (inv_pos (plus one t) Hs))))).
  - apply (req_trans (plus (mult (plus one t) (inv_pos (plus one t) Hs))
                           (opp (mult (inv_pos (plus one t) Hs) one)))
                     (plus (mult (inv_pos (plus one t) Hs) (plus one t))
                           (mult (inv_pos (plus one t) Hs) (opp one)))
                     (mult (plus (plus one t) (opp one)) (inv_pos (plus one t) Hs))).
    + exact (req_plus_compat (mult (plus one t) (inv_pos (plus one t) Hs))
               (mult (inv_pos (plus one t) Hs) (plus one t))
               (opp (mult (inv_pos (plus one t) Hs) one))
               (mult (inv_pos (plus one t) Hs) (opp one))
               (mult_comm (plus one t) (inv_pos (plus one t) Hs))
               (req_sym (mult (inv_pos (plus one t) Hs) (opp one))
                        (opp (mult (inv_pos (plus one t) Hs) one))
                        (lrdf_mult_opp_r (inv_pos (plus one t) Hs) one))).
    + apply (req_trans (plus (mult (inv_pos (plus one t) Hs) (plus one t))
                             (mult (inv_pos (plus one t) Hs) (opp one)))
                       (mult (inv_pos (plus one t) Hs) (plus (plus one t) (opp one)))
                       (mult (plus (plus one t) (opp one)) (inv_pos (plus one t) Hs))).
      * exact (req_sym (mult (inv_pos (plus one t) Hs) (plus (plus one t) (opp one)))
                       (plus (mult (inv_pos (plus one t) Hs) (plus one t))
                             (mult (inv_pos (plus one t) Hs) (opp one)))
                       (distrib (inv_pos (plus one t) Hs) (plus one t) (opp one))).
      * exact (mult_comm (inv_pos (plus one t) Hs) (plus (plus one t) (opp one))).
Defined.

(* 1.2: ring identity t + (inv(1+t) - 1) = t^2 * inv(1+t) (the chain is    *)
(* the locally rebuilt reverse step Hsetio, then distributivity and the    *)
(* locally rebuilt req_minus(1+t)=t step Hld3; both are carrier-           *)
(* specialized clean-extraction algebra)                                   *)
Lemma lrdf_t_plus_inv_minus_one : forall (t : R) (Hs : lt zero (plus one t)),
  req (plus t (req_minus (inv_pos (plus one t) Hs) one))
      (mult (mult t t) (inv_pos (plus one t) Hs)).
Proof.
  intros t Hs.
  (* carrier-specialized local rebuild of the req_minus(1+t)=t and        *)
  (* inv(1+t)-1 = -(t*inv(1+t)) steps (clean-extraction algebra only)     *)
  assert (Hld3 : req (req_minus (plus one t) one) t).
  { unfold req_minus.
    apply (req_trans (plus (plus one t) (opp one)) (plus (plus t one) (opp one)) t).
    - exact (req_plus_compat (plus one t) (plus t one) (opp one) (opp one)
               (plus_comm one t) (req_refl (opp one))).
    - apply (req_trans (plus (plus t one) (opp one)) (plus t (plus one (opp one))) t).
      + exact (req_sym (plus t (plus one (opp one))) (plus (plus t one) (opp one))
                 (plus_assoc t one (opp one))).
      + apply (req_trans (plus t (plus one (opp one))) (plus t zero) t).
        * exact (req_plus_compat t t (plus one (opp one)) zero
                   (req_refl t) (plus_opp one)).
        * exact (plus_zero t). }
  assert (Hcancel : forall u v : R, req u (plus (plus u v) (opp v))).
  { intros u v.
    apply (req_trans u (plus u (plus v (opp v))) (plus (plus u v) (opp v))).
    - apply req_sym.
      apply (req_trans (plus u (plus v (opp v))) (plus u zero) u).
      + exact (req_plus_compat u u (plus v (opp v)) zero (req_refl u) (plus_opp v)).
      + exact (plus_zero u).
    - exact (plus_assoc u v (opp v)). }
  assert (Hsetio : req (mult t (inv_pos (plus one t) Hs))
                       (opp (req_minus (inv_pos (plus one t) Hs) one))).
  { unfold req_minus.
    assert (HA1 : req one (plus (mult one (inv_pos (plus one t) Hs))
                                (mult t (inv_pos (plus one t) Hs)))).
    { apply (req_trans one (mult (plus one t) (inv_pos (plus one t) Hs))
                       (plus (mult one (inv_pos (plus one t) Hs))
                             (mult t (inv_pos (plus one t) Hs)))).
      - apply req_sym.
        exact (inv_pos_correct (plus one t) Hs).
      - apply (req_trans (mult (plus one t) (inv_pos (plus one t) Hs))
                         (mult (inv_pos (plus one t) Hs) (plus one t))
                         (plus (mult one (inv_pos (plus one t) Hs))
                               (mult t (inv_pos (plus one t) Hs)))).
        ++ exact (mult_comm (plus one t) (inv_pos (plus one t) Hs)).
        ++ apply (req_trans (mult (inv_pos (plus one t) Hs) (plus one t))
                            (plus (mult (inv_pos (plus one t) Hs) one)
                                  (mult (inv_pos (plus one t) Hs) t))
                            (plus (mult one (inv_pos (plus one t) Hs))
                                  (mult t (inv_pos (plus one t) Hs)))).
           ** exact (distrib (inv_pos (plus one t) Hs) one t).
           ** exact (req_plus_compat (mult (inv_pos (plus one t) Hs) one)
                        (mult one (inv_pos (plus one t) Hs))
                        (mult (inv_pos (plus one t) Hs) t)
                        (mult t (inv_pos (plus one t) Hs))
                        (mult_comm (inv_pos (plus one t) Hs) one)
                        (mult_comm (inv_pos (plus one t) Hs) t)). }
    assert (HA2 : req one (plus (inv_pos (plus one t) Hs)
                                (mult t (inv_pos (plus one t) Hs)))).
    { apply (req_trans one (plus (mult one (inv_pos (plus one t) Hs))
                                 (mult t (inv_pos (plus one t) Hs)))
                        (plus (inv_pos (plus one t) Hs)
                              (mult t (inv_pos (plus one t) Hs)))).
      - exact HA1.
      - exact (req_plus_compat (mult one (inv_pos (plus one t) Hs))
                  (inv_pos (plus one t) Hs)
                  (mult t (inv_pos (plus one t) Hs))
                  (mult t (inv_pos (plus one t) Hs))
                  (req_trans (mult one (inv_pos (plus one t) Hs))
                     (mult (inv_pos (plus one t) Hs) one)
                     (inv_pos (plus one t) Hs)
                     (mult_comm one (inv_pos (plus one t) Hs))
                     (mult_one (inv_pos (plus one t) Hs)))
                  (req_refl (mult t (inv_pos (plus one t) Hs)))). }
    apply (req_trans (mult t (inv_pos (plus one t) Hs))
                     (plus (plus (mult t (inv_pos (plus one t) Hs))
                                 (inv_pos (plus one t) Hs))
                           (opp (inv_pos (plus one t) Hs)))
                     (opp (plus (inv_pos (plus one t) Hs) (opp one)))).
    - exact (Hcancel (mult t (inv_pos (plus one t) Hs))
                     (inv_pos (plus one t) Hs)).
    - apply (req_trans (plus (plus (mult t (inv_pos (plus one t) Hs))
                                   (inv_pos (plus one t) Hs))
                             (opp (inv_pos (plus one t) Hs)))
                       (plus one (opp (inv_pos (plus one t) Hs)))
                       (opp (plus (inv_pos (plus one t) Hs) (opp one)))).
      + exact (req_plus_compat (plus (mult t (inv_pos (plus one t) Hs))
                                     (inv_pos (plus one t) Hs))
                  one
                  (opp (inv_pos (plus one t) Hs))
                  (opp (inv_pos (plus one t) Hs))
                  (req_trans (plus (mult t (inv_pos (plus one t) Hs))
                                   (inv_pos (plus one t) Hs))
                             (plus (inv_pos (plus one t) Hs)
                                   (mult t (inv_pos (plus one t) Hs)))
                             one
                             (plus_comm (mult t (inv_pos (plus one t) Hs))
                                        (inv_pos (plus one t) Hs))
                             (req_sym one (plus (inv_pos (plus one t) Hs)
                                                (mult t (inv_pos (plus one t) Hs)))
                                       HA2))
                  (req_refl (opp (inv_pos (plus one t) Hs)))).
      + apply (req_trans (plus one (opp (inv_pos (plus one t) Hs)))
                         (plus (opp (inv_pos (plus one t) Hs)) one)
                         (opp (plus (inv_pos (plus one t) Hs) (opp one)))).
        * exact (plus_comm one (opp (inv_pos (plus one t) Hs))).
        * apply req_sym.
          apply (req_trans (opp (plus (inv_pos (plus one t) Hs) (opp one)))
                           (plus (opp (inv_pos (plus one t) Hs))
                                 (opp (opp one)))
                           (plus (opp (inv_pos (plus one t) Hs)) one)).
          -- exact (req_opp_plus (inv_pos (plus one t) Hs) (opp one)).
          -- exact (req_plus_compat (opp (inv_pos (plus one t) Hs))
                       (opp (inv_pos (plus one t) Hs))
                       (opp (opp one)) one
                       (req_refl (opp (inv_pos (plus one t) Hs)))
                       (req_double_neg one)). }
  apply (req_trans (plus t (plus (inv_pos (plus one t) Hs) (opp one)))
                   (plus t (opp (mult t (inv_pos (plus one t) Hs))))
                   (mult (mult t t) (inv_pos (plus one t) Hs))).
  - apply (req_plus_compat t t (plus (inv_pos (plus one t) Hs) (opp one))
              (opp (mult t (inv_pos (plus one t) Hs)))
              (req_refl t)
              (req_trans (plus (inv_pos (plus one t) Hs) (opp one))
                         (opp (opp (plus (inv_pos (plus one t) Hs) (opp one))))
                         (opp (mult t (inv_pos (plus one t) Hs)))
                         (req_sym (opp (opp (plus (inv_pos (plus one t) Hs) (opp one))))
                                  (plus (inv_pos (plus one t) Hs) (opp one))
                                  (req_double_neg
                                     (plus (inv_pos (plus one t) Hs) (opp one))))
                         (req_sym (opp (mult t (inv_pos (plus one t) Hs)))
                                  (opp (opp (plus (inv_pos (plus one t) Hs) (opp one))))
                                  (req_opp_compat (mult t (inv_pos (plus one t) Hs))
                                     (opp (plus (inv_pos (plus one t) Hs) (opp one)))
                                     (req_trans (mult t (inv_pos (plus one t) Hs))
                                        (opp (req_minus (inv_pos (plus one t) Hs) one))
                                        (opp (plus (inv_pos (plus one t) Hs) (opp one)))
                                        Hsetio
                                        (req_opp_compat (req_minus (inv_pos (plus one t) Hs) one)
                                           (plus (inv_pos (plus one t) Hs) (opp one))
                                           (lrdf_req_minus_unfold
                                              (inv_pos (plus one t) Hs) one))))))).
  - apply (req_trans (plus t (opp (mult t (inv_pos (plus one t) Hs))))
                     (plus (mult t one) (mult t (opp (inv_pos (plus one t) Hs))))
                     (mult (mult t t) (inv_pos (plus one t) Hs))).
    + exact (req_plus_compat t (mult t one)
               (opp (mult t (inv_pos (plus one t) Hs)))
               (mult t (opp (inv_pos (plus one t) Hs)))
               (req_sym (mult t one) t (mult_one t))
               (req_sym (mult t (opp (inv_pos (plus one t) Hs)))
                        (opp (mult t (inv_pos (plus one t) Hs)))
                        (lrdf_mult_opp_r t (inv_pos (plus one t) Hs)))).
    + apply (req_trans (plus (mult t one) (mult t (opp (inv_pos (plus one t) Hs))))
                       (mult t (plus one (opp (inv_pos (plus one t) Hs))))
                       (mult (mult t t) (inv_pos (plus one t) Hs))).
      * exact (req_sym (mult t (plus one (opp (inv_pos (plus one t) Hs))))
                       (plus (mult t one) (mult t (opp (inv_pos (plus one t) Hs))))
                       (distrib t one (opp (inv_pos (plus one t) Hs)))).
      * apply (req_trans (mult t (plus one (opp (inv_pos (plus one t) Hs))))
                         (mult t (mult (plus (plus one t) (opp one))
                                       (inv_pos (plus one t) Hs)))
                         (mult (mult t t) (inv_pos (plus one t) Hs))).
        -- apply (req_mult_compat t t
                     (plus one (opp (inv_pos (plus one t) Hs)))
                     (mult (plus (plus one t) (opp one)) (inv_pos (plus one t) Hs))
                     (req_refl t) (lrdf_inner_one_opp_inv t Hs)).
        -- apply (req_trans (mult t (mult (plus (plus one t) (opp one))
                                            (inv_pos (plus one t) Hs)))
                            (mult t (mult t (inv_pos (plus one t) Hs)))
                            (mult (mult t t) (inv_pos (plus one t) Hs))).
           ++ apply (req_mult_compat t t
                        (mult (plus (plus one t) (opp one)) (inv_pos (plus one t) Hs))
                        (mult t (inv_pos (plus one t) Hs))
                        (req_refl t)
                        (req_mult_compat (plus (plus one t) (opp one)) t
                           (inv_pos (plus one t) Hs) (inv_pos (plus one t) Hs)
                           (req_trans (plus (plus one t) (opp one))
                              (req_minus (plus one t) one)
                              t
                              (req_sym (plus (plus one t) (opp one))
                                 (req_minus (plus one t) one)
                                 (lrdf_req_minus_unfold (plus one t) one))
                              Hld3)
                           (req_refl (inv_pos (plus one t) Hs)))).
           ++ exact (mult_assoc t t (inv_pos (plus one t) Hs)).
Defined.

(* 1.3: |t| < 1/2 implies 1/2 <= 1+t (the S1 argument slot, left opp       *)
(* cancellation, and the one = 1 - 1/2 chain)                              *)
Lemma lrdf_half_le_one_t : forall t : R,
  lt (abs t) (inv_pos (plus one one) req_two_pos) ->
  le (inv_pos (plus one one) req_two_pos) (plus one t).
Proof.
  intros t Hlt.
  assert (Hle0 : le zero
    (plus (inv_pos (plus one one) req_two_pos) t)).
  { exact (lt_le_iff zero (plus (inv_pos (plus one one) req_two_pos) t)
             (inl (lrdf_abs_lower_pos t (inv_pos (plus one one) req_two_pos) Hlt))). }
  assert (Hcancel : req (plus (opp (inv_pos (plus one one) req_two_pos))
                              (plus (inv_pos (plus one one) req_two_pos) t))
                        t).
  { exact (lrdf_cancel_l_opp (inv_pos (plus one one) req_two_pos) t). }
  assert (Hoeq : le (opp (inv_pos (plus one one) req_two_pos)) t).
  { apply (le_id_l (opp (inv_pos (plus one one) req_two_pos))
                   (plus (opp (inv_pos (plus one one) req_two_pos)) zero) t
             (req_sym (plus (opp (inv_pos (plus one one) req_two_pos)) zero)
                      (opp (inv_pos (plus one one) req_two_pos))
                      (plus_zero (opp (inv_pos (plus one one) req_two_pos))))).
    apply (le_id_r (plus (opp (inv_pos (plus one one) req_two_pos)) zero)
                   (plus (opp (inv_pos (plus one one) req_two_pos))
                         (plus (inv_pos (plus one one) req_two_pos) t))
                   t
                   Hcancel).
    exact (le_plus_compat (opp (inv_pos (plus one one) req_two_pos))
                          (opp (inv_pos (plus one one) req_two_pos))
                          zero
                          (plus (inv_pos (plus one one) req_two_pos) t)
                          (le_refl (opp (inv_pos (plus one one) req_two_pos)))
                          Hle0). }
  assert (Hone : req (plus (inv_pos (plus one one) req_two_pos)
                           (inv_pos (plus one one) req_two_pos))
                     one).
  { exact (req_trans (plus (inv_pos (plus one one) req_two_pos)
                           (inv_pos (plus one one) req_two_pos))
                     (plus (mult (inv_pos (plus one one) req_two_pos) one)
                           (mult (inv_pos (plus one one) req_two_pos) one))
                     one
                     (req_plus_compat (inv_pos (plus one one) req_two_pos)
                        (mult (inv_pos (plus one one) req_two_pos) one)
                        (inv_pos (plus one one) req_two_pos)
                        (mult (inv_pos (plus one one) req_two_pos) one)
                        (req_sym (mult (inv_pos (plus one one) req_two_pos) one)
                                 (inv_pos (plus one one) req_two_pos)
                                 (mult_one (inv_pos (plus one one) req_two_pos)))
                        (req_sym (mult (inv_pos (plus one one) req_two_pos) one)
                                 (inv_pos (plus one one) req_two_pos)
                                 (mult_one (inv_pos (plus one one) req_two_pos))))
                     (req_half_twice one req_two_pos)). }
  assert (Hone' : req (plus one (opp (inv_pos (plus one one) req_two_pos)))
                      (inv_pos (plus one one) req_two_pos)).
  { apply (req_trans (plus one (opp (inv_pos (plus one one) req_two_pos)))
                     (plus (plus (inv_pos (plus one one) req_two_pos)
                                 (inv_pos (plus one one) req_two_pos))
                           (opp (inv_pos (plus one one) req_two_pos)))
                     (inv_pos (plus one one) req_two_pos)).
    - exact (req_plus_compat one
                (plus (inv_pos (plus one one) req_two_pos)
                      (inv_pos (plus one one) req_two_pos))
                (opp (inv_pos (plus one one) req_two_pos))
                (opp (inv_pos (plus one one) req_two_pos))
                (req_sym (plus (inv_pos (plus one one) req_two_pos)
                               (inv_pos (plus one one) req_two_pos))
                         one Hone)
                (req_refl (opp (inv_pos (plus one one) req_two_pos)))).
    - apply (req_trans (plus (plus (inv_pos (plus one one) req_two_pos)
                                   (inv_pos (plus one one) req_two_pos))
                             (opp (inv_pos (plus one one) req_two_pos)))
                       (plus (inv_pos (plus one one) req_two_pos)
                             (plus (inv_pos (plus one one) req_two_pos)
                                   (opp (inv_pos (plus one one) req_two_pos))))
                       (inv_pos (plus one one) req_two_pos)).
      + exact (req_sym (plus (inv_pos (plus one one) req_two_pos)
                             (plus (inv_pos (plus one one) req_two_pos)
                                   (opp (inv_pos (plus one one) req_two_pos))))
                       (plus (plus (inv_pos (plus one one) req_two_pos)
                                   (inv_pos (plus one one) req_two_pos))
                             (opp (inv_pos (plus one one) req_two_pos)))
                       (plus_assoc (inv_pos (plus one one) req_two_pos)
                                   (inv_pos (plus one one) req_two_pos)
                                   (opp (inv_pos (plus one one) req_two_pos)))).
      + apply (req_trans (plus (inv_pos (plus one one) req_two_pos)
                               (plus (inv_pos (plus one one) req_two_pos)
                                     (opp (inv_pos (plus one one) req_two_pos))))
                         (plus (inv_pos (plus one one) req_two_pos) zero)
                         (inv_pos (plus one one) req_two_pos)).
        * exact (req_plus_compat (inv_pos (plus one one) req_two_pos)
                    (inv_pos (plus one one) req_two_pos)
                    (plus (inv_pos (plus one one) req_two_pos)
                          (opp (inv_pos (plus one one) req_two_pos)))
                    zero
                    (req_refl (inv_pos (plus one one) req_two_pos))
                    (plus_opp (inv_pos (plus one one) req_two_pos))).
        * exact (plus_zero (inv_pos (plus one one) req_two_pos)). }
  exact (le_id_l (inv_pos (plus one one) req_two_pos)
                 (plus one (opp (inv_pos (plus one one) req_two_pos)))
                 (plus one t)
                 (req_sym (plus one (opp (inv_pos (plus one one) req_two_pos)))
                          (inv_pos (plus one one) req_two_pos)
                          Hone')
                 (le_plus_compat one one
                    (opp (inv_pos (plus one one) req_two_pos)) t
                    (le_refl one) Hoeq)).
Defined.

(* 1.4: the core theorem (shared by the A/B pieces): 0 < 1+t, 1/2 <= 1+t   *)
(* and |t| <= eps/2 imply |log(1+t) - t| <= eps*|t| (the eps-free arm of   *)
(* the main theorem X)                                                     *)
Lemma lrdf_core_abs_bound :
  forall (t eps : R)
    (H1t : lt zero (plus one t))
    (Hhalf : le (inv_pos (plus one one) req_two_pos) (plus one t))
    (Htb : le (abs t) (mult (inv_pos (plus one one) req_two_pos) eps))
    (Heps : lt zero eps),
    le (abs (plus (log (plus one t) H1t) (opp t))) (mult eps (abs t)).
Proof.
  intros t eps H1t Hhalf Htb Heps.
  (* carrier-specialized local rebuild of req_minus(1+t)=t (clean algebra) *)
  assert (Hld3 : req (req_minus (plus one t) one) t).
  { unfold req_minus.
    apply (req_trans (plus (plus one t) (opp one)) (plus (plus t one) (opp one)) t).
    - exact (req_plus_compat (plus one t) (plus t one) (opp one) (opp one)
               (plus_comm one t) (req_refl (opp one))).
    - apply (req_trans (plus (plus t one) (opp one)) (plus t (plus one (opp one))) t).
      + exact (req_sym (plus t (plus one (opp one))) (plus (plus t one) (opp one))
                 (plus_assoc t one (opp one))).
      + apply (req_trans (plus t (plus one (opp one))) (plus t zero) t).
        * exact (req_plus_compat t t (plus one (opp one)) zero
                   (req_refl t) (plus_opp one)).
        * exact (plus_zero t). }
  (* the log-linear cut, rebuilt on the plain bound slot + the inr arm     *)
  assert (Hloglin : le (log (plus one t) H1t) t).
  { apply (le_trans (log (plus one t) H1t) (req_minus (plus one t) one) t).
    - exact (sl_log_le_linear (plus one t) H1t).
    - exact (inr Hld3). }
  assert (HA : le (plus (log (plus one t) H1t) (opp t)) zero).
  { apply (le_id_r (plus (log (plus one t) H1t) (opp t))
                   (plus t (opp t)) zero (plus_opp t)).
    apply (le_id_l (plus (log (plus one t) H1t) (opp t))
                   (plus (log (plus one t) H1t) (opp t))
                   (plus t (opp t))
                   (req_refl (plus (log (plus one t) H1t) (opp t)))).
    exact (le_plus_compat (log (plus one t) H1t) t (opp t) (opp t)
             Hloglin (le_refl (opp t))). }
  assert (HA2 : le (plus (log (plus one t) H1t) (opp t)) (mult eps (abs t))).
  { exact (le_trans (plus (log (plus one t) H1t) (opp t)) zero (mult eps (abs t))
              HA (req_rdf_zero_le_mult_abs sl_abs_nonneg eps t Heps)). }
  assert (HreqX : req (opp (plus (log (plus one t) H1t) (opp t)))
                      (plus t (opp (log (plus one t) H1t)))).
  { exact (req_trans (opp (plus (log (plus one t) H1t) (opp t)))
                     (plus (opp (log (plus one t) H1t)) (opp (opp t)))
                     (plus t (opp (log (plus one t) H1t)))
                     (req_opp_plus (log (plus one t) H1t) (opp t))
                     (req_trans (plus (opp (log (plus one t) H1t)) (opp (opp t)))
                                (plus (opp (log (plus one t) H1t)) t)
                                (plus t (opp (log (plus one t) H1t)))
                                (req_plus_compat (opp (log (plus one t) H1t))
                                   (opp (log (plus one t) H1t))
                                   (opp (opp t)) t
                                   (req_refl (opp (log (plus one t) H1t)))
                                   (req_double_neg t))
                                (plus_comm (opp (log (plus one t) H1t)) t))). }
  assert (HC : le (plus t (opp (log (plus one t) H1t)))
                  (mult (mult t t) (inv_pos (plus one t) H1t))).
  { apply (le_trans (plus t (opp (log (plus one t) H1t)))
                    (plus t (log (inv_pos (plus one t) H1t)
                                 (inv_pos_pos (plus one t) H1t)))
                    (mult (mult t t) (inv_pos (plus one t) H1t))).
    - apply (le_plus_compat t t
               (opp (log (plus one t) H1t))
               (log (inv_pos (plus one t) H1t)
                    (inv_pos_pos (plus one t) H1t))
               (le_refl t)).
      exact (inr (req_sym (log (inv_pos (plus one t) H1t)
                              (inv_pos_pos (plus one t) H1t))
                            (opp (log (plus one t) H1t))
                            (req_log_inv_one_inv sl_log_req_compat (plus one t) H1t))).
    - apply (le_trans (plus t (log (inv_pos (plus one t) H1t)
                                   (inv_pos_pos (plus one t) H1t)))
                      (plus t (req_minus (inv_pos (plus one t) H1t) one))
                      (mult (mult t t) (inv_pos (plus one t) H1t))).
      + exact (le_plus_compat t t
                 (log (inv_pos (plus one t) H1t) (inv_pos_pos (plus one t) H1t))
                 (req_minus (inv_pos (plus one t) H1t) one)
                 (le_refl t)
                 (sl_log_le_linear (inv_pos (plus one t) H1t)
                    (inv_pos_pos (plus one t) H1t))).
      + exact (inr (lrdf_t_plus_inv_minus_one t H1t)). }
  assert (HB1 : le (opp (plus (log (plus one t) H1t) (opp t)))
                   (mult (mult t t) (inv_pos (plus one t) H1t))).
  { exact (le_id_l (opp (plus (log (plus one t) H1t) (opp t)))
                   (plus t (opp (log (plus one t) H1t)))
                   (mult (mult t t) (inv_pos (plus one t) H1t))
                   HreqX HC). }
  assert (Hprem : le one (mult (plus one t) (plus one one))).
  { apply (le_id_l one
             (mult (inv_pos (plus one one) req_two_pos) (plus one one))
             (mult (plus one t) (plus one one))).
    - exact (req_sym (mult (inv_pos (plus one one) req_two_pos) (plus one one)) one
                       (req_trans (mult (inv_pos (plus one one) req_two_pos) (plus one one))
                       (mult (plus one one) (inv_pos (plus one one) req_two_pos))
                       one
                       (mult_comm (inv_pos (plus one one) req_two_pos) (plus one one))
                       (inv_pos_correct (plus one one) req_two_pos))).
    - exact (le_mult_compat (inv_pos (plus one one) req_two_pos) (plus one t)
               (plus one one) (req_two_pos) Hhalf). }
  assert (Hinvs2 : le (inv_pos (plus one t) H1t) (plus one one)).
  { exact (lrdf_inv_le_of_one_le_mul (plus one t) (plus one one) H1t Hprem). }
  assert (HD2 : le (mult (mult t t) (inv_pos (plus one t) H1t))
                   (mult (mult t t) (plus one one))).
  { apply (le_id_l (mult (mult t t) (inv_pos (plus one t) H1t))
                   (mult (inv_pos (plus one t) H1t) (mult t t))
                   (mult (mult t t) (plus one one))
                   (mult_comm (mult t t) (inv_pos (plus one t) H1t))).
    apply (le_id_r (mult (inv_pos (plus one t) H1t) (mult t t))
                   (mult (plus one one) (mult t t))
                   (mult (mult t t) (plus one one))
                   (mult_comm (plus one one) (mult t t))).
    exact (le_mult_compat_weak (inv_pos (plus one t) H1t) (plus one one) (mult t t)
             (lrdf_sq_nonneg t) Hinvs2). }
  assert (HH : le (mult t t)
                  (mult (abs t)
                    (mult (inv_pos (plus one one) req_two_pos) eps))).
  { exact (le_trans (mult t t) (mult (abs t) (abs t))
              (mult (abs t) (mult (inv_pos (plus one one) req_two_pos) eps))
              (lrdf_sq_le_abs_sq t)
              (req_le_mult_compat_r (abs t) (abs t)
                 (mult (inv_pos (plus one one) req_two_pos) eps)
                 (sl_abs_nonneg t) Htb)). }
  assert (RING2 : req (mult (plus one one)
                            (mult (abs t) (mult (inv_pos (plus one one) req_two_pos) eps)))
                     (mult eps (abs t))).
  { exact (req_trans (mult (plus one one) (mult (abs t) (mult (inv_pos (plus one one) req_two_pos) eps))) (mult (mult (plus one one) (abs t)) (mult (inv_pos (plus one one) req_two_pos) eps)) (mult eps (abs t)) (mult_assoc (plus one one) (abs t) (mult (inv_pos (plus one one) req_two_pos) eps)) (req_trans (mult (mult (plus one one) (abs t)) (mult (inv_pos (plus one one) req_two_pos) eps)) (mult (mult (abs t) (plus one one)) (mult (inv_pos (plus one one) req_two_pos) eps)) (mult eps (abs t)) (req_mult_compat (mult (plus one one) (abs t))
                    (mult (abs t) (plus one one))
                    (mult (inv_pos (plus one one) req_two_pos) eps) (mult (inv_pos (plus one one) req_two_pos) eps)
                    (mult_comm (plus one one) (abs t))
                    (req_refl (mult (inv_pos (plus one one) req_two_pos) eps))) (req_trans (mult (mult (abs t) (plus one one)) (mult (inv_pos (plus one one) req_two_pos) eps)) (mult (abs t) (mult (plus one one) (mult (inv_pos (plus one one) req_two_pos) eps))) (mult eps (abs t)) (req_sym (mult (abs t) (mult (plus one one) (mult (inv_pos (plus one one) req_two_pos) eps)))
             (mult (mult (abs t) (plus one one)) (mult (inv_pos (plus one one) req_two_pos) eps))
             (mult_assoc (abs t) (plus one one) (mult (inv_pos (plus one one) req_two_pos) eps))) (req_trans (mult (abs t) (mult (plus one one) (mult (inv_pos (plus one one) req_two_pos) eps))) (mult (abs t) (mult (mult (plus one one) (inv_pos (plus one one) req_two_pos)) eps)) (mult eps (abs t)) (req_mult_compat (abs t) (abs t)
   (mult (plus one one) (mult (inv_pos (plus one one) req_two_pos) eps))
   (mult (mult (plus one one) (inv_pos (plus one one) req_two_pos)) eps)
   (req_refl (abs t))
   (mult_assoc (plus one one) (inv_pos (plus one one) req_two_pos) eps)) (req_trans (mult (abs t) (mult (mult (plus one one) (inv_pos (plus one one) req_two_pos)) eps)) (mult (abs t) (mult one eps)) (mult eps (abs t)) (req_mult_compat (abs t) (abs t)
   (mult (mult (plus one one) (inv_pos (plus one one) req_two_pos)) eps)
   (mult one eps)
   (req_refl (abs t))
   (req_mult_compat (mult (plus one one) (inv_pos (plus one one) req_two_pos)) one eps eps
      (inv_pos_correct (plus one one) req_two_pos)
      (req_refl eps))) (req_trans (mult (abs t) (mult one eps)) (mult (abs t) eps) (mult eps (abs t)) (req_mult_compat (abs t) (abs t)
   (mult one eps) eps
   (req_refl (abs t))
   (req_trans (mult one eps) (mult eps one) eps
      (mult_comm one eps) (mult_one eps))) (mult_comm (abs t) eps))))))). }
  assert (HD3 : le (mult (mult t t) (plus one one)) (mult eps (abs t))).
  { apply (le_id_l (mult (mult t t) (plus one one))
                   (plus (mult t t) (mult t t))
                   (mult eps (abs t))).
    apply (req_trans (mult (mult t t) (plus one one))
                     (mult (plus one one) (mult t t))
                     (plus (mult t t) (mult t t))
                     (mult_comm (mult t t) (plus one one))
                     (req_two_mult (mult t t))).
    apply (le_trans (plus (mult t t) (mult t t))
                    (plus (mult (abs t) (mult (inv_pos (plus one one) req_two_pos) eps))
                          (mult (abs t) (mult (inv_pos (plus one one) req_two_pos) eps)))
                    (mult eps (abs t))).
    - exact (le_plus_compat (mult t t) (mult (abs t) (mult (inv_pos (plus one one) req_two_pos) eps))
                            (mult t t) (mult (abs t) (mult (inv_pos (plus one one) req_two_pos) eps))
                            HH HH).
    - apply (le_id_r (plus (mult (abs t) (mult (inv_pos (plus one one) req_two_pos) eps)) (mult (abs t) (mult (inv_pos (plus one one) req_two_pos) eps)))
                     (mult (plus one one) (mult (abs t) (mult (inv_pos (plus one one) req_two_pos) eps)))
                     (mult eps (abs t))).
      + exact RING2.
      + apply (le_id_l (plus (mult (abs t) (mult (inv_pos (plus one one) req_two_pos) eps)) (mult (abs t) (mult (inv_pos (plus one one) req_two_pos) eps)))
                       (mult (plus one one) (mult (abs t) (mult (inv_pos (plus one one) req_two_pos) eps)))
                       (mult (plus one one) (mult (abs t) (mult (inv_pos (plus one one) req_two_pos) eps)))).
        * exact (req_sym (mult (plus one one) (mult (abs t) (mult (inv_pos (plus one one) req_two_pos) eps)))
                         (plus (mult (abs t) (mult (inv_pos (plus one one) req_two_pos) eps)) (mult (abs t) (mult (inv_pos (plus one one) req_two_pos) eps)))
                         (req_two_mult (mult (abs t) (mult (inv_pos (plus one one) req_two_pos) eps)))).
        * exact (le_refl (mult (plus one one) (mult (abs t) (mult (inv_pos (plus one one) req_two_pos) eps)))).
  }
  assert (HB2 : le (opp (plus (log (plus one t) H1t) (opp t)))
                   (mult eps (abs t))).
  { exact (le_trans (opp (plus (log (plus one t) H1t) (opp t)))
                    (mult (mult t t) (inv_pos (plus one t) H1t))
                    (mult eps (abs t)) HB1
                    (le_trans (mult (mult t t) (inv_pos (plus one t) H1t))
                              (mult (mult t t) (plus one one))
                              (mult eps (abs t)) HD2 HD3)). }
  exact (lrdf_abs_le_intro (plus (log (plus one t) H1t) (opp t))
           (mult eps (abs t)) HA2 HB2).
Defined.

(* ====================================================================== *)
(* Part 2: the two main theorems                                          *)
(* ====================================================================== *)

(* Upper face: y |-> log y is differentiable with df y := inv y.           *)
(* delta := min(x/2, (eps*x/2)*x); the upper side D <= 0 is the sharp       *)
(* sharp log-linear cut and the lower side is |D| <= 2t^2 <= eps*|h|. *)
Theorem lrdf_log_root : forall (Hpos : forall y : R, lt zero y),
  reqRDF (fun y : R => log y (Hpos y)).
Proof.
  intros Hpos.
  exists (fun y : R => inv_pos y (Hpos y)).
  intros x eps Heps.
  assert (Hx : lt zero x) by exact (Hpos x).
  assert (Hdl : lt zero (mult (inv_pos (plus one one) req_two_pos) x)).
  { exact (mult_positive (inv_pos (plus one one) req_two_pos) x (inv_pos_pos (plus one one) req_two_pos) Hx). }
  assert (Hepsx : lt zero (mult eps x)) by exact (mult_positive eps x Heps Hx).
  assert (Hdr : lt zero (mult (mult (inv_pos (plus one one) req_two_pos) (mult eps x)) x)).
  { exact (mult_positive (mult (inv_pos (plus one one) req_two_pos) (mult eps x)) x
             (mult_positive (inv_pos (plus one one) req_two_pos) (mult eps x)
                (inv_pos_pos (plus one one) req_two_pos) Hepsx)
             Hx). }
  exists (min (mult (inv_pos (plus one one) req_two_pos) x)
              (mult (mult (inv_pos (plus one one) req_two_pos) (mult eps x)) x)).
  split.
  - exact (min_pos (mult (inv_pos (plus one one) req_two_pos) x)
                   (mult (mult (inv_pos (plus one one) req_two_pos) (mult eps x)) x) Hdl Hdr).
  - intros h Hh.
    assert (Hhl : lt (abs h) (mult (inv_pos (plus one one) req_two_pos) x)).
    { exact (lt_le_trans (abs h)
               (min (mult (inv_pos (plus one one) req_two_pos) x)
                    (mult (mult (inv_pos (plus one one) req_two_pos) (mult eps x)) x))
               (mult (inv_pos (plus one one) req_two_pos) x)
               Hh (min_le_l_plain (mult (inv_pos (plus one one) req_two_pos) x)
                     (mult (mult (inv_pos (plus one one) req_two_pos) (mult eps x)) x))). }
    assert (Hhr : lt (abs h) (mult (mult (inv_pos (plus one one) req_two_pos) (mult eps x)) x)).
    { exact (lt_le_trans (abs h)
               (min (mult (inv_pos (plus one one) req_two_pos) x)
                    (mult (mult (inv_pos (plus one one) req_two_pos) (mult eps x)) x))
               (mult (mult (inv_pos (plus one one) req_two_pos) (mult eps x)) x)
               Hh (min_le_r_plain (mult (inv_pos (plus one one) req_two_pos) x)
                     (mult (mult (inv_pos (plus one one) req_two_pos) (mult eps x)) x))). }
    assert (Ht2 : lt (abs (mult h (inv_pos x Hx))) (inv_pos (plus one one) req_two_pos)).
    { exact (lrdf_t_lt_of x h (inv_pos (plus one one) req_two_pos) Hx Hhl). }
    assert (Hte :
      lt (abs (mult h (inv_pos x Hx))) (mult (inv_pos (plus one one) req_two_pos) (mult eps x))).
    { exact (lrdf_t_lt_of x h (mult (inv_pos (plus one one) req_two_pos) (mult eps x)) Hx Hhr). }
    assert (H1t : lt zero (plus one (mult h (inv_pos x Hx)))).
    { exact (lrdf_abs_lower_pos (mult h (inv_pos x Hx)) one
               (lt_le_trans (abs (mult h (inv_pos x Hx))) (inv_pos (plus one one) req_two_pos) one
                  Ht2 req_rdf_half_le_one)). }
    assert (Hhalf : le (inv_pos (plus one one) req_two_pos) (plus one (mult h (inv_pos x Hx)))).
    { exact (lrdf_half_le_one_t (mult h (inv_pos x Hx)) Ht2). }
    assert (Hm : lt zero (mult x (plus one (mult h (inv_pos x Hx))))).
    { exact (mult_positive x (plus one (mult h (inv_pos x Hx))) Hx H1t). }
    assert (Hxh : lt zero (plus x h)).
    { exact (req_lt_compat zero zero
               (mult x (plus one (mult h (inv_pos x Hx)))) (plus x h)
               (req_refl zero)
               (req_sym (plus x h)
                  (mult x (plus one (mult h (inv_pos x Hx))))
                  (lrdf_xh_eq x h Hx))
               Hm). }
    assert (HEq : req (plus (log (plus x h) Hxh)
                            (opp (plus (log x Hx) (mult (inv_pos x Hx) h))))
                      (plus (log (plus one (mult h (inv_pos x Hx))) H1t)
                            (opp (mult h (inv_pos x Hx))))).
    { apply (req_trans (plus (log (plus x h) Hxh)
                             (opp (plus (log x Hx) (mult (inv_pos x Hx) h))))
                       (plus (log (plus x h) Hxh)
                             (plus (opp (log x Hx))
                                   (opp (mult (inv_pos x Hx) h))))
                       (plus (log (plus one (mult h (inv_pos x Hx))) H1t)
                             (opp (mult h (inv_pos x Hx))))).
      - exact (req_plus_compat (log (plus x h) Hxh) (log (plus x h) Hxh)
                 (opp (plus (log x Hx) (mult (inv_pos x Hx) h)))
                 (plus (opp (log x Hx)) (opp (mult (inv_pos x Hx) h)))
                 (req_refl (log (plus x h) Hxh))
                 (req_opp_plus (log x Hx) (mult (inv_pos x Hx) h))).
      - apply (req_trans (plus (log (plus x h) Hxh)
                               (plus (opp (log x Hx))
                                     (opp (mult (inv_pos x Hx) h))))
                         (plus (plus (log (plus x h) Hxh) (opp (log x Hx)))
                               (opp (mult (inv_pos x Hx) h)))
                         (plus (log (plus one (mult h (inv_pos x Hx))) H1t)
                               (opp (mult h (inv_pos x Hx))))).
        + exact (plus_assoc (log (plus x h) Hxh) (opp (log x Hx))
                            (opp (mult (inv_pos x Hx) h))).
        + apply (req_trans
                   (plus (plus (log (plus x h) Hxh) (opp (log x Hx)))
                         (opp (mult (inv_pos x Hx) h)))
                   (plus (log (plus one (mult h (inv_pos x Hx))) H1t)
                         (opp (mult (inv_pos x Hx) h)))
                   (plus (log (plus one (mult h (inv_pos x Hx))) H1t)
                         (opp (mult h (inv_pos x Hx))))).
          * apply (req_plus_compat
                     (plus (log (plus x h) Hxh) (opp (log x Hx)))
                     (log (plus one (mult h (inv_pos x Hx))) H1t)
                     (opp (mult (inv_pos x Hx) h))
                     (opp (mult (inv_pos x Hx) h))
                     (req_trans
                        (plus (log (plus x h) Hxh) (opp (log x Hx)))
                        (plus (log (mult x (plus one (mult h (inv_pos x Hx)))) Hm)
                              (opp (log x Hx)))
                        (log (plus one (mult h (inv_pos x Hx))) H1t)
                        (req_plus_compat (log (plus x h) Hxh)
                           (log (mult x (plus one (mult h (inv_pos x Hx)))) Hm)
                           (opp (log x Hx)) (opp (log x Hx))
                           (sl_log_req_compat (plus x h)
                              (mult x (plus one (mult h (inv_pos x Hx))))
                              Hxh Hm (lrdf_xh_eq x h Hx))
                           (req_refl (opp (log x Hx))))
                        (req_trans
                           (plus (log (mult x (plus one (mult h (inv_pos x Hx)))) Hm)
                                 (opp (log x Hx)))
                           (plus (plus (log x Hx)
                                       (log (plus one (mult h (inv_pos x Hx))) H1t))
                                 (opp (log x Hx)))
                           (log (plus one (mult h (inv_pos x Hx))) H1t)
                           (req_plus_compat
                              (log (mult x (plus one (mult h (inv_pos x Hx)))) Hm)
                              (plus (log x Hx)
                                    (log (plus one (mult h (inv_pos x Hx))) H1t))
                              (opp (log x Hx)) (opp (log x Hx))
                              (req_trans
                                 (log (mult x (plus one (mult h (inv_pos x Hx)))) Hm)
                                 (log (mult x (plus one (mult h (inv_pos x Hx))))
                                    (mult_positive x (plus one (mult h (inv_pos x Hx)))
                                       Hx H1t))
                                 (plus (log x Hx)
                                       (log (plus one (mult h (inv_pos x Hx))) H1t))
                                 (sl_log_req_compat
                                    (mult x (plus one (mult h (inv_pos x Hx))))
                                    (mult x (plus one (mult h (inv_pos x Hx)))) Hm
                                    (mult_positive x (plus one (mult h (inv_pos x Hx)))
                                       Hx H1t)
                                    (req_refl
                                       (mult x (plus one (mult h (inv_pos x Hx))))))
                                 (log_mult x (plus one (mult h (inv_pos x Hx))) Hx H1t))
                              (req_refl (opp (log x Hx))))
                           (lrdf_cancel_r (log x Hx)
                              (log (plus one (mult h (inv_pos x Hx))) H1t))))
                     (req_refl (opp (mult (inv_pos x Hx) h)))).
          * exact (req_plus_compat
                     (log (plus one (mult h (inv_pos x Hx))) H1t)
                     (log (plus one (mult h (inv_pos x Hx))) H1t)
                     (opp (mult (inv_pos x Hx) h))
                     (opp (mult h (inv_pos x Hx)))
                     (req_refl (log (plus one (mult h (inv_pos x Hx))) H1t))
                     (req_opp_compat (mult (inv_pos x Hx) h)
                        (mult h (inv_pos x Hx)) (mult_comm (inv_pos x Hx) h))). }
    assert (Hcore :
      le (abs (plus (log (plus one (mult h (inv_pos x Hx))) H1t)
                    (opp (mult h (inv_pos x Hx)))))
         (mult (mult eps x) (abs (mult h (inv_pos x Hx))))).
    { exact (lrdf_core_abs_bound (mult h (inv_pos x Hx)) (mult eps x)
               H1t Hhalf
               (lt_le_iff (abs (mult h (inv_pos x Hx)))
                  (mult (inv_pos (plus one one) req_two_pos) (mult eps x))
                  (inl Hte))
               Hepsx). }
    assert (Hscale :
      req (mult (mult eps x) (abs (mult h (inv_pos x Hx))))
          (mult eps (abs h))).
    { apply (req_trans (mult (mult eps x) (abs (mult h (inv_pos x Hx))))
                       (mult (mult eps x) (mult (abs h) (inv_pos x Hx)))
                       (mult eps (abs h))).
      - exact (req_mult_compat (mult eps x) (mult eps x)
                 (abs (mult h (inv_pos x Hx))) (mult (abs h) (inv_pos x Hx))
                 (req_refl (mult eps x))
                 (lrdf_t_abs_eq x h Hx)).
      - apply (req_trans (mult (mult eps x) (mult (abs h) (inv_pos x Hx)))
                         (mult eps (mult (abs h) (mult x (inv_pos x Hx))))
                         (mult eps (abs h))).
        + exact (req_trans (mult (mult eps x) (mult (abs h) (inv_pos x Hx)))
                           (mult eps (mult x (mult (abs h) (inv_pos x Hx))))
                           (mult eps (mult (abs h) (mult x (inv_pos x Hx))))
                           (req_sym (mult eps (mult x (mult (abs h) (inv_pos x Hx))))
                                    (mult (mult eps x) (mult (abs h) (inv_pos x Hx)))
                                    (mult_assoc eps x (mult (abs h) (inv_pos x Hx))))
                           (req_mult_compat eps eps
                              (mult x (mult (abs h) (inv_pos x Hx)))
                              (mult (abs h) (mult x (inv_pos x Hx)))
                              (req_refl eps)
                              (req_trans (mult x (mult (abs h) (inv_pos x Hx)))
                                 (mult (mult (abs h) (inv_pos x Hx)) x)
                                 (mult (abs h) (mult x (inv_pos x Hx)))
                                 (mult_comm x (mult (abs h) (inv_pos x Hx)))
                                 (req_trans (mult (mult (abs h) (inv_pos x Hx)) x)
                                    (mult (abs h) (mult (inv_pos x Hx) x))
                                    (mult (abs h) (mult x (inv_pos x Hx)))
                                    (req_sym (mult (abs h) (mult (inv_pos x Hx) x))
                                             (mult (mult (abs h) (inv_pos x Hx)) x)
                                             (mult_assoc (abs h) (inv_pos x Hx) x))
                                    (req_mult_compat (abs h) (abs h)
                                       (mult (inv_pos x Hx) x)
                                       (mult x (inv_pos x Hx))
                                       (req_refl (abs h))
                                       (mult_comm (inv_pos x Hx) x)))))).
        + apply (req_trans (mult eps (mult (abs h) (mult x (inv_pos x Hx))))
                           (mult eps (mult (abs h) one))
                           (mult eps (abs h))).
          * exact (req_mult_compat eps eps
                     (mult (abs h) (mult x (inv_pos x Hx)))
                     (mult (abs h) one)
                     (req_refl eps)
                     (req_mult_compat (abs h) (abs h)
                        (mult x (inv_pos x Hx)) one
                        (req_refl (abs h)) (inv_pos_correct x Hx))).
          * exact (req_mult_compat eps eps (mult (abs h) one) (abs h)
                     (req_refl eps) (mult_one (abs h))). }
    exact (le_id_l
             (abs (req_minus (log (plus x h) (Hpos (plus x h)))
                     (plus (log x (Hpos x)) (mult (inv_pos x (Hpos x)) h))))
             (abs (plus (log (plus one (mult h (inv_pos x Hx))) H1t)
                        (opp (mult h (inv_pos x Hx)))))
             (mult eps (abs h))
             (req_abs_compat
                (req_minus (log (plus x h) (Hpos (plus x h)))
                   (plus (log x (Hpos x)) (mult (inv_pos x (Hpos x)) h)))
                (plus (log (plus one (mult h (inv_pos x Hx))) H1t)
                      (opp (mult h (inv_pos x Hx))))
                (req_trans
                   (req_minus (log (plus x h) (Hpos (plus x h)))
                      (plus (log x (Hpos x)) (mult (inv_pos x (Hpos x)) h)))
                   (plus (log (plus x h) Hxh)
                         (opp (plus (log x Hx) (mult (inv_pos x Hx) h))))
                   (plus (log (plus one (mult h (inv_pos x Hx))) H1t)
                         (opp (mult h (inv_pos x Hx))))
                   (req_plus_compat
                      (log (plus x h) (Hpos (plus x h)))
                      (log (plus x h) Hxh)
                      (opp (plus (log x (Hpos x)) (mult (inv_pos x (Hpos x)) h)))
                      (opp (plus (log x Hx) (mult (inv_pos x Hx) h)))
                      (sl_log_req_compat (plus x h) (plus x h)
                         (Hpos (plus x h)) Hxh (req_refl (plus x h)))
                      (req_opp_compat
                         (plus (log x (Hpos x)) (mult (inv_pos x (Hpos x)) h))
                         (plus (log x Hx) (mult (inv_pos x Hx) h))
                         (req_plus_compat
                            (log x (Hpos x)) (log x Hx)
                            (mult (inv_pos x (Hpos x)) h) (mult (inv_pos x Hx) h)
                            (sl_log_req_compat x x (Hpos x) Hx (req_refl x))
                            (req_mult_compat (inv_pos x (Hpos x)) (inv_pos x Hx)
                               h h
                               (inv_pos_ext x x (Hpos x) Hx (req_refl x))
                               (req_refl h)))))
                   HEq))
             (le_id_r
                (abs (plus (log (plus one (mult h (inv_pos x Hx))) H1t)
                           (opp (mult h (inv_pos x Hx)))))
                (mult (mult eps x) (abs (mult h (inv_pos x Hx))))
                (mult eps (abs h)) Hscale Hcore)).
Defined.

(* Chain face: z |-> log(g z) is differentiable whenever g is.             *)
(* df z := inv(g z) * dg z; tt := (g(z+h) - g z) * inv(g z); the error      *)
(* splits as X + err * inv (lrdf_opp_split_eq) under a double (eps/2)|h|   *)
(* budget.                                                                 *)
Theorem lrdf_rdf_log_diff :
  forall (g : R -> R) (Hg : forall y : R, lt zero (g y)) (dg : reqRDF g),
    reqRDF (fun z : R => log (g z) (Hg z)).
Proof.
  intros g Hg dg.
  exists (fun z : R => mult (inv_pos (g z) (Hg z)) (rdf_df g dg z)).
  intros z eps Heps.
  assert (Hs : lt zero (g z)) by exact (Hg z).
  assert (Hef : lt zero (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))).
  { exact (mult_positive (mult (inv_pos (plus one one) req_two_pos) eps) (g z)
             (req_rdf_half_pos eps Heps) Hs). }
  destruct (rdf_correct g dg z
              (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z)) Hef)
    as [d1 [Hd1 Hd2]].
  assert (HK : lt zero
    (mult (plus (abs (rdf_df g dg z))
                (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z)))
          (inv_pos (g z) (Hg z)))).
  { exact (mult_positive
             (plus (abs (rdf_df g dg z))
                   (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z)))
             (inv_pos (g z) (Hg z))
             (req_plus_le_lt_pos (abs (rdf_df g dg z))
                (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))
                (sl_abs_nonneg (rdf_df g dg z)) Hef)
             (inv_pos_pos (g z) (Hg z))). }
  assert (HKinv : lt zero
    (inv_pos (mult (plus (abs (rdf_df g dg z))
                       (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z)))
                 (inv_pos (g z) (Hg z))) HK)).
  { exact (inv_pos_pos (mult (plus (abs (rdf_df g dg z))
                                 (mult (mult (inv_pos (plus one one) req_two_pos) eps)
                                       (g z)))
                            (inv_pos (g z) (Hg z))) HK). }
  assert (HepsX : lt zero
    (mult (mult (inv_pos (plus one one) req_two_pos) eps)
          (inv_pos (mult (plus (abs (rdf_df g dg z))
                             (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z)))
                       (inv_pos (g z) (Hg z))) HK))).
  { exact (mult_positive (mult (inv_pos (plus one one) req_two_pos) eps)
             (inv_pos (mult (plus (abs (rdf_df g dg z))
                                (mult (mult (inv_pos (plus one one) req_two_pos) eps)
                                      (g z)))
                          (inv_pos (g z) (Hg z))) HK)
             (req_rdf_half_pos eps Heps) HKinv). }
  assert (Hda : lt zero
    (mult (mult (inv_pos (plus one one) req_two_pos)
                (mult (mult (inv_pos (plus one one) req_two_pos) eps)
                      (inv_pos (mult (plus (abs (rdf_df g dg z))
                                         (mult (mult (inv_pos (plus one one) req_two_pos) eps)
                                               (g z)))
                                    (inv_pos (g z) (Hg z))) HK)))
                (inv_pos (mult (plus (abs (rdf_df g dg z))
                                   (mult (mult (inv_pos (plus one one) req_two_pos) eps)
                                         (g z)))
                              (inv_pos (g z) (Hg z))) HK))).
  { exact (mult_positive
             (mult (inv_pos (plus one one) req_two_pos)
                   (mult (mult (inv_pos (plus one one) req_two_pos) eps)
                         (inv_pos (mult (plus (abs (rdf_df g dg z))
                                            (mult (mult (inv_pos (plus one one) req_two_pos) eps)
                                                  (g z)))
                                       (inv_pos (g z) (Hg z))) HK)))
             (inv_pos (mult (plus (abs (rdf_df g dg z))
                                (mult (mult (inv_pos (plus one one) req_two_pos) eps)
                                      (g z)))
                          (inv_pos (g z) (Hg z))) HK)
             (mult_positive (inv_pos (plus one one) req_two_pos)
                (mult (mult (inv_pos (plus one one) req_two_pos) eps)
                      (inv_pos (mult (plus (abs (rdf_df g dg z))
                                         (mult (mult (inv_pos (plus one one) req_two_pos) eps)
                                               (g z)))
                                    (inv_pos (g z) (Hg z))) HK))
                (inv_pos_pos (plus one one) req_two_pos) HepsX)
             HKinv). }
  assert (Hdpos : lt zero
    (mult (inv_pos (plus one one) req_two_pos)
          (inv_pos (mult (plus (abs (rdf_df g dg z))
                             (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z)))
                       (inv_pos (g z) (Hg z))) HK))).
  { exact (mult_positive (inv_pos (plus one one) req_two_pos)
             (inv_pos (mult (plus (abs (rdf_df g dg z))
                                (mult (mult (inv_pos (plus one one) req_two_pos) eps)
                                      (g z)))
                          (inv_pos (g z) (Hg z))) HK)
             (inv_pos_pos (plus one one) req_two_pos) HKinv). }
  exists (min (min d1
                  (mult (mult (inv_pos (plus one one) req_two_pos)
                              (mult (mult (inv_pos (plus one one) req_two_pos) eps)
                                    (inv_pos (mult (plus (abs (rdf_df g dg z))
                                                       (mult (mult (inv_pos (plus one one) req_two_pos) eps)
                                                             (g z)))
                                                  (inv_pos (g z) (Hg z))) HK)))
                        (inv_pos (mult (plus (abs (rdf_df g dg z))
                                           (mult (mult (inv_pos (plus one one) req_two_pos) eps)
                                                 (g z)))
                                      (inv_pos (g z) (Hg z))) HK)))
                  (mult (inv_pos (plus one one) req_two_pos)
                        (inv_pos (mult (plus (abs (rdf_df g dg z))
                                           (mult (mult (inv_pos (plus one one) req_two_pos) eps)
                                                 (g z)))
                                      (inv_pos (g z) (Hg z))) HK))).
  split.
  - exact (min_pos (min d1
                       (mult (mult (inv_pos (plus one one) req_two_pos)
                                   (mult (mult (inv_pos (plus one one) req_two_pos) eps)
                                         (inv_pos (mult (plus (abs (rdf_df g dg z))
                                                            (mult (mult (inv_pos (plus one one) req_two_pos) eps)
                                                                  (g z)))
                                                       (inv_pos (g z) (Hg z))) HK)))
                         (inv_pos (mult (plus (abs (rdf_df g dg z))
                                            (mult (mult (inv_pos (plus one one) req_two_pos) eps)
                                                  (g z)))
                                       (inv_pos (g z) (Hg z))) HK)))
                   (mult (inv_pos (plus one one) req_two_pos)
                         (inv_pos (mult (plus (abs (rdf_df g dg z))
                                            (mult (mult (inv_pos (plus one one) req_two_pos) eps)
                                                  (g z)))
                                       (inv_pos (g z) (Hg z))) HK))
                   (min_pos d1
                      (mult (mult (inv_pos (plus one one) req_two_pos)
                                  (mult (mult (inv_pos (plus one one) req_two_pos) eps)
                                        (inv_pos (mult (plus (abs (rdf_df g dg z))
                                                           (mult (mult (inv_pos (plus one one) req_two_pos) eps)
                                                                 (g z)))
                                                      (inv_pos (g z) (Hg z))) HK)))
                        (inv_pos (mult (plus (abs (rdf_df g dg z))
                                           (mult (mult (inv_pos (plus one one) req_two_pos) eps)
                                                 (g z)))
                                      (inv_pos (g z) (Hg z))) HK))
                      Hd1 Hda)
                   Hdpos).
  - intros h Hh.
    assert (Hh_d1 : lt (abs h) d1).
    { exact (lt_le_trans (abs h) (min d1 (mult (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) d1
               (lt_le_trans (abs h) (min (min d1 (mult (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (mult (inv_pos (plus one one) req_two_pos) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (min d1 (mult (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))
                  Hh (min_le_l_plain (min d1 (mult (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (mult (inv_pos (plus one one) req_two_pos) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))))
               (min_le_l_plain d1 (mult (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))). }
    assert (Hh_da : lt (abs h) (mult (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))).
    { exact (lt_le_trans (abs h) (min d1 (mult (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (mult (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))
               (lt_le_trans (abs h) (min (min d1 (mult (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (mult (inv_pos (plus one one) req_two_pos) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (min d1 (mult (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))
                  Hh (min_le_l_plain (min d1 (mult (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (mult (inv_pos (plus one one) req_two_pos) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))))
               (min_le_r_plain d1 (mult (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))). }
    assert (Hh_dp : lt (abs h) (mult (inv_pos (plus one one) req_two_pos) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))).
    { exact (lt_le_trans (abs h) (min (min d1 (mult (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (mult (inv_pos (plus one one) req_two_pos) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (mult (inv_pos (plus one one) req_two_pos) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))
               Hh (min_le_r_plain (min d1 (mult (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (mult (inv_pos (plus one one) req_two_pos) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))). }
    assert (He : le (abs (req_minus (g (plus z h)) (g z))) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (abs h))).
    { exact (req_rdf_delta_bound (g (plus z h)) (g z) (rdf_df g dg z)
               (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z)) h (Hd2 h Hh_d1)). }

    assert (RINGKa : req (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (mult (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))).
    { exact (req_trans (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (mult (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))
                 (mult (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))
                 (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))
                 (mult_assoc (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))
                 (req_trans (mult (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))
                    (mult (mult (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z)))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))
                    (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))
                    (req_mult_compat (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))) (mult (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z)))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)
                       (mult_comm (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))) (req_refl (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))
                    (req_trans (mult (mult (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z)))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))
                       (mult (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))
                       (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))
                       (req_sym (mult (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))
                          (mult (mult (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z)))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))
                          (mult_assoc (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))
                       (req_trans (mult (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))
                          (mult (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) one)
                          (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))
                          (req_mult_compat (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)) one
                             (req_refl (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))) (inv_pos_correct (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))
                          (mult_one (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))))))). }

    assert (RINGKd : req (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (mult (inv_pos (plus one one) req_two_pos) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (inv_pos (plus one one) req_two_pos)).
    { exact (req_trans (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (mult (inv_pos (plus one one) req_two_pos) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))
                 (mult (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (inv_pos (plus one one) req_two_pos)) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))
                 (inv_pos (plus one one) req_two_pos)
                 (mult_assoc (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (inv_pos (plus one one) req_two_pos) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))
                 (req_trans (mult (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (inv_pos (plus one one) req_two_pos)) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))
                    (mult (mult (inv_pos (plus one one) req_two_pos) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z)))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))
                    (inv_pos (plus one one) req_two_pos)
                    (req_mult_compat (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (inv_pos (plus one one) req_two_pos)) (mult (inv_pos (plus one one) req_two_pos) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z)))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)
                       (mult_comm (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (inv_pos (plus one one) req_two_pos)) (req_refl (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))
                    (req_trans (mult (mult (inv_pos (plus one one) req_two_pos) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z)))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))
                       (mult (inv_pos (plus one one) req_two_pos) (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))
                       (inv_pos (plus one one) req_two_pos)
                       (req_sym (mult (inv_pos (plus one one) req_two_pos) (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))
                          (mult (mult (inv_pos (plus one one) req_two_pos) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z)))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))
                          (mult_assoc (inv_pos (plus one one) req_two_pos) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))
                       (req_trans (mult (inv_pos (plus one one) req_two_pos) (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))
                          (mult (inv_pos (plus one one) req_two_pos) one)
                          (inv_pos (plus one one) req_two_pos)
                          (req_mult_compat (inv_pos (plus one one) req_two_pos) (inv_pos (plus one one) req_two_pos) (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)) one
                             (req_refl (inv_pos (plus one one) req_two_pos)) (inv_pos_correct (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))
                          (mult_one (inv_pos (plus one one) req_two_pos)))))). }

    assert (HtK : le (abs (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))) (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (abs h))).
    { exact (le_id_l (abs (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z))))
                (mult (abs (req_minus (g (plus z h)) (g z))) (inv_pos (g z) (Hg z)))
                (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (abs h))
                (lrdf_t_abs_eq (g z) (req_minus (g (plus z h)) (g z)) (Hg z))
                (le_id_r (mult (abs (req_minus (g (plus z h)) (g z))) (inv_pos (g z) (Hg z)))
                   (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (abs h)) (inv_pos (g z) (Hg z)))
                   (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (abs h))
                   (req_trans (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (abs h)) (inv_pos (g z) (Hg z)))
                      (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (mult (abs h) (inv_pos (g z) (Hg z))))
                      (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (abs h))
                      (req_sym (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (mult (abs h) (inv_pos (g z) (Hg z))))
                         (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (abs h)) (inv_pos (g z) (Hg z)))
                         (mult_assoc (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (abs h) (inv_pos (g z) (Hg z))))
                      (req_trans (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (mult (abs h) (inv_pos (g z) (Hg z))))
                         (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (mult (inv_pos (g z) (Hg z)) (abs h)))
                         (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (abs h))
                         (req_mult_compat (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (mult (abs h) (inv_pos (g z) (Hg z))) (mult (inv_pos (g z) (Hg z)) (abs h))
                            (req_refl (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z)))) (mult_comm (abs h) (inv_pos (g z) (Hg z))))
                         (mult_assoc (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z)) (abs h))))
                   (le_mult_compat (abs (req_minus (g (plus z h)) (g z)))
                      (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (abs h)) (inv_pos (g z) (Hg z)) (inv_pos_pos (g z) (Hg z)) He))). }
    assert (Hb_core : le (abs (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z))))
                        (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))).
    { exact (lt_le_iff (abs (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z))))
               (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))
               (inl (lt_id_r (abs (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z))))
                       (mult (mult (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))))
                       (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))
                       (req_trans (mult (mult (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z)))) (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (mult (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))
                          (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))
                          (mult_comm (mult (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z)))) RINGKa)
                       (le_lt_trans (abs (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z))))
                          (mult (abs h) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))))
                          (mult (mult (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))))
                          (le_id_r (abs (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z))))
                             (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (abs h))
                             (mult (abs h) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))))
                             (req_sym (mult (abs h) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z)))) (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (abs h))
                                (mult_comm (abs h) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z)))))
                             HtK)
                          (lt_mult_compat (abs h) (mult (mult (inv_pos (plus one one) req_two_pos) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK Hh_da))))). }
    assert (Hlt_i2 : lt (abs (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))) (inv_pos (plus one one) req_two_pos)).
    { exact (lt_id_r (abs (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z))))
               (mult (mult (inv_pos (plus one one) req_two_pos) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))))
               (inv_pos (plus one one) req_two_pos)
               (req_trans (mult (mult (inv_pos (plus one one) req_two_pos) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z)))) (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (mult (inv_pos (plus one one) req_two_pos) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK))) (inv_pos (plus one one) req_two_pos)
                  (mult_comm (mult (inv_pos (plus one one) req_two_pos) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z)))) RINGKd)
               (le_lt_trans (abs (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z))))
                  (mult (abs h) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))))
                  (mult (mult (inv_pos (plus one one) req_two_pos) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))))
                  (le_id_r (abs (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z))))
                     (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (abs h))
                     (mult (abs h) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))))
                     (req_sym (mult (abs h) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z)))) (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (abs h))
                        (mult_comm (abs h) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z)))))
                     HtK)
                  (lt_mult_compat (abs h) (mult (inv_pos (plus one one) req_two_pos) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK Hh_dp))). }

    assert (Htt_split : req (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z))) (plus (mult (mult (inv_pos (g z) (Hg z)) (rdf_df g dg z)) h) (mult (inv_pos (g z) (Hg z)) (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h)))))).
    { exact (req_trans (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))
                (mult (plus (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h))) (mult (rdf_df g dg z) h)) (inv_pos (g z) (Hg z)))
                (plus (mult (mult (inv_pos (g z) (Hg z)) (rdf_df g dg z)) h) (mult (inv_pos (g z) (Hg z)) (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h)))))
                (req_mult_compat (req_minus (g (plus z h)) (g z)) (plus (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h))) (mult (rdf_df g dg z) h)) (inv_pos (g z) (Hg z)) (inv_pos (g z) (Hg z))
                   (req_minus_split (g (plus z h)) (g z) (mult (rdf_df g dg z) h)) (req_refl (inv_pos (g z) (Hg z))))
                (req_trans (mult (plus (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h))) (mult (rdf_df g dg z) h)) (inv_pos (g z) (Hg z)))
                   (mult (inv_pos (g z) (Hg z)) (plus (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h))) (mult (rdf_df g dg z) h)))
                   (plus (mult (mult (inv_pos (g z) (Hg z)) (rdf_df g dg z)) h) (mult (inv_pos (g z) (Hg z)) (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h)))))
                   (mult_comm (plus (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h))) (mult (rdf_df g dg z) h)) (inv_pos (g z) (Hg z)))
                   (req_trans (mult (inv_pos (g z) (Hg z)) (plus (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h))) (mult (rdf_df g dg z) h)))
                      (plus (mult (inv_pos (g z) (Hg z)) (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h)))) (mult (inv_pos (g z) (Hg z)) (mult (rdf_df g dg z) h)))
                      (plus (mult (mult (inv_pos (g z) (Hg z)) (rdf_df g dg z)) h) (mult (inv_pos (g z) (Hg z)) (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h)))))
                      (distrib (inv_pos (g z) (Hg z)) (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h))) (mult (rdf_df g dg z) h))
                      (req_trans (plus (mult (inv_pos (g z) (Hg z)) (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h)))) (mult (inv_pos (g z) (Hg z)) (mult (rdf_df g dg z) h)))
                         (plus (mult (inv_pos (g z) (Hg z)) (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h)))) (mult (mult (inv_pos (g z) (Hg z)) (rdf_df g dg z)) h))
                         (plus (mult (mult (inv_pos (g z) (Hg z)) (rdf_df g dg z)) h) (mult (inv_pos (g z) (Hg z)) (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h)))))
                         (req_plus_compat (mult (inv_pos (g z) (Hg z)) (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h)))) (mult (inv_pos (g z) (Hg z)) (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h)))) (mult (inv_pos (g z) (Hg z)) (mult (rdf_df g dg z) h)) (mult (mult (inv_pos (g z) (Hg z)) (rdf_df g dg z)) h)
                            (req_refl (mult (inv_pos (g z) (Hg z)) (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h))))) (mult_assoc (inv_pos (g z) (Hg z)) (rdf_df g dg z) h))
                         (plus_comm (mult (inv_pos (g z) (Hg z)) (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h)))) (mult (mult (inv_pos (g z) (Hg z)) (rdf_df g dg z)) h)))))). }
    assert (H1t : lt zero (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z))))).
    { exact (lrdf_abs_lower_pos (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z))) one
               (lt_le_trans (abs (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z))))
                  (inv_pos (plus one one) req_two_pos) one Hlt_i2 req_rdf_half_le_one)). }
    assert (Hhalf : le (inv_pos (plus one one) req_two_pos)
                        (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z))))).
    { exact (lrdf_half_le_one_t (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z))) Hlt_i2). }
    assert (Hprod : req (g (plus z h))
                        (mult (g z) (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))))).
    { exact (req_trans (g (plus z h))
               (plus (g z) (req_minus (g (plus z h)) (g z)))
               (mult (g z) (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))))
               (lrdf_plus_minus (g (plus z h)) (g z))
               (lrdf_s_plus_eq (g z) (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z))
                  (inv_pos_correct (g z) (Hg z)))). }
    assert (Hlogchain : req (plus (log (g (plus z h)) (Hg (plus z h))) (opp (log (g z) (Hg z))))
                            (log (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))) H1t)).
    { exact (req_trans
               (plus (log (g (plus z h)) (Hg (plus z h))) (opp (log (g z) (Hg z))))
               (plus (log (mult (g z) (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))))
                        (mult_positive (g z)
                           (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z))))
                           (Hg z) H1t))
                     (opp (log (g z) (Hg z))))
               (log (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))) H1t)
               (req_plus_compat (log (g (plus z h)) (Hg (plus z h)))
                  (log (mult (g z) (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))))
                     (mult_positive (g z)
                        (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z))))
                        (Hg z) H1t))
                  (opp (log (g z) (Hg z))) (opp (log (g z) (Hg z)))
                  (sl_log_req_compat (g (plus z h))
                     (mult (g z) (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))))
                     (Hg (plus z h))
                     (mult_positive (g z)
                        (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z))))
                        (Hg z) H1t)
                     Hprod)
                  (req_refl (opp (log (g z) (Hg z)))))
               (req_trans
                  (plus (log (mult (g z) (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))))
                           (mult_positive (g z)
                              (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z))))
                              (Hg z) H1t))
                        (opp (log (g z) (Hg z))))
                  (plus (plus (log (g z) (Hg z))
                              (log (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))) H1t))
                        (opp (log (g z) (Hg z))))
                  (log (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))) H1t)
                  (req_plus_compat
                     (log (mult (g z) (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))))
                        (mult_positive (g z)
                           (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z))))
                           (Hg z) H1t))
                     (plus (log (g z) (Hg z))
                           (log (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))) H1t))
                     (opp (log (g z) (Hg z))) (opp (log (g z) (Hg z)))
                     (log_mult (g z)
                        (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z))))
                        (Hg z) H1t)
                     (req_refl (opp (log (g z) (Hg z)))))
                  (lrdf_cancel_r (log (g z) (Hg z))
                     (log (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))) H1t)))). }
    assert (HEq : req (plus (log (g (plus z h)) (Hg (plus z h)))
                            (opp (plus (log (g z) (Hg z)) (mult (mult (inv_pos (g z) (Hg z)) (rdf_df g dg z)) h))))
                      (plus (plus (log (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))) H1t)
                                  (opp (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))))
                            (mult (inv_pos (g z) (Hg z)) (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h)))))).
    { exact (req_trans
               (plus (log (g (plus z h)) (Hg (plus z h)))
                     (opp (plus (log (g z) (Hg z)) (mult (mult (inv_pos (g z) (Hg z)) (rdf_df g dg z)) h))))
               (plus (log (g (plus z h)) (Hg (plus z h)))
                     (plus (opp (log (g z) (Hg z))) (opp (mult (mult (inv_pos (g z) (Hg z)) (rdf_df g dg z)) h))))
               (plus (plus (log (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))) H1t)
                           (opp (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))))
                     (mult (inv_pos (g z) (Hg z)) (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h)))))
               (req_plus_compat (log (g (plus z h)) (Hg (plus z h))) (log (g (plus z h)) (Hg (plus z h)))
                  (opp (plus (log (g z) (Hg z)) (mult (mult (inv_pos (g z) (Hg z)) (rdf_df g dg z)) h)))
                  (plus (opp (log (g z) (Hg z))) (opp (mult (mult (inv_pos (g z) (Hg z)) (rdf_df g dg z)) h)))
                  (req_refl (log (g (plus z h)) (Hg (plus z h))))
                  (req_opp_plus (log (g z) (Hg z)) (mult (mult (inv_pos (g z) (Hg z)) (rdf_df g dg z)) h)))
               (req_trans
                  (plus (log (g (plus z h)) (Hg (plus z h)))
                        (plus (opp (log (g z) (Hg z))) (opp (mult (mult (inv_pos (g z) (Hg z)) (rdf_df g dg z)) h))))
                  (plus (plus (log (g (plus z h)) (Hg (plus z h))) (opp (log (g z) (Hg z))))
                        (opp (mult (mult (inv_pos (g z) (Hg z)) (rdf_df g dg z)) h)))
                  (plus (plus (log (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))) H1t)
                              (opp (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))))
                        (mult (inv_pos (g z) (Hg z)) (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h)))))
                  (plus_assoc (log (g (plus z h)) (Hg (plus z h))) (opp (log (g z) (Hg z)))
                     (opp (mult (mult (inv_pos (g z) (Hg z)) (rdf_df g dg z)) h)))
                  (req_trans
                     (plus (plus (log (g (plus z h)) (Hg (plus z h))) (opp (log (g z) (Hg z))))
                           (opp (mult (mult (inv_pos (g z) (Hg z)) (rdf_df g dg z)) h)))
                     (plus (log (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))) H1t)
                           (opp (mult (mult (inv_pos (g z) (Hg z)) (rdf_df g dg z)) h)))
                     (plus (plus (log (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))) H1t)
                                 (opp (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))))
                           (mult (inv_pos (g z) (Hg z)) (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h)))))
                     (req_plus_compat
                        (plus (log (g (plus z h)) (Hg (plus z h))) (opp (log (g z) (Hg z))))
                        (log (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))) H1t)
                        (opp (mult (mult (inv_pos (g z) (Hg z)) (rdf_df g dg z)) h))
                        (opp (mult (mult (inv_pos (g z) (Hg z)) (rdf_df g dg z)) h))
                        Hlogchain
                        (req_refl (opp (mult (mult (inv_pos (g z) (Hg z)) (rdf_df g dg z)) h))))
                     (req_trans
                        (plus (log (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))) H1t)
                              (opp (mult (mult (inv_pos (g z) (Hg z)) (rdf_df g dg z)) h)))
                        (plus (log (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))) H1t)
                              (plus (opp (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z))))
                                    (mult (inv_pos (g z) (Hg z))
                                          (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h))))))
                        (plus (plus (log (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))) H1t)
                                    (opp (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))))
                              (mult (inv_pos (g z) (Hg z))
                                    (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h)))))
                        (req_plus_compat
                           (log (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))) H1t)
                           (log (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))) H1t)
                           (opp (mult (mult (inv_pos (g z) (Hg z)) (rdf_df g dg z)) h))
                           (plus (opp (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z))))
                                 (mult (inv_pos (g z) (Hg z))
                                       (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h)))))
                           (req_refl (log (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))) H1t))
                           (lrdf_opp_split_eq (mult (mult (inv_pos (g z) (Hg z)) (rdf_df g dg z)) h)
                              (mult (inv_pos (g z) (Hg z))
                                    (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h))))
                              (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))
                              Htt_split))
                        (plus_assoc
                           (log (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))) H1t)
                           (opp (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z))))
                           (mult (inv_pos (g z) (Hg z))
                                 (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h))))))))). }
    assert (HX : le (abs (plus (log (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))) H1t)
                               (opp (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z))))))
                    (mult (mult (mult (inv_pos (plus one one) req_two_pos) eps)
                                (inv_pos (mult (plus (abs (rdf_df g dg z))
                                                   (mult (mult (inv_pos (plus one one) req_two_pos) eps)
                                                         (g z)))
                                              (inv_pos (g z) (Hg z))) HK))
                          (abs (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))))).
    { exact (lrdf_core_abs_bound (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))
               (mult (mult (inv_pos (plus one one) req_two_pos) eps)
                     (inv_pos (mult (plus (abs (rdf_df g dg z))
                                        (mult (mult (inv_pos (plus one one) req_two_pos) eps)
                                              (g z)))
                                 (inv_pos (g z) (Hg z))) HK))
               H1t Hhalf Hb_core HepsX). }
    assert (HX2 : le (abs (plus (log (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))) H1t) (opp (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z))))))
                     (mult (mult (inv_pos (plus one one) req_two_pos) eps) (abs h))).
    { exact (le_trans
                (abs (plus (log (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))) H1t) (opp (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z))))))
                (mult (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)) (abs (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))))
                (mult (mult (inv_pos (plus one one) req_two_pos) eps) (abs h))
                HX
                (le_trans
                   (mult (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)) (abs (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))))
                   (mult (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)) (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (abs h)))
                   (mult (mult (inv_pos (plus one one) req_two_pos) eps) (abs h))
                   (req_le_mult_compat_r (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)) (abs (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))) (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (abs h))
                      (lt_le_iff zero (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)) (inl HepsX)) HtK)
                   (le_id_l
                      (mult (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)) (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (abs h)))
                      (mult (mult (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z)))) (abs h))
                      (mult (mult (inv_pos (plus one one) req_two_pos) eps) (abs h))
                      (mult_assoc (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (abs h))
                      (le_id_l
                         (mult (mult (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z)))) (abs h))
                         (mult (mult (mult (inv_pos (plus one one) req_two_pos) eps) (mult (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))))) (abs h))
                         (mult (mult (inv_pos (plus one one) req_two_pos) eps) (abs h))
                         (req_mult_compat (mult (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))))
                            (mult (mult (inv_pos (plus one one) req_two_pos) eps) (mult (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z)))))
                            (abs h) (abs h)
                            (req_sym (mult (mult (inv_pos (plus one one) req_two_pos) eps) (mult (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z)))))
                               (mult (mult (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))))
                               (mult_assoc (mult (inv_pos (plus one one) req_two_pos) eps) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z)))))
                            (req_refl (abs h)))
                         (le_id_l
                            (mult (mult (mult (inv_pos (plus one one) req_two_pos) eps) (mult (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))))) (abs h))
                            (mult (mult (mult (inv_pos (plus one one) req_two_pos) eps) one) (abs h))
                            (mult (mult (inv_pos (plus one one) req_two_pos) eps) (abs h))
                            (req_mult_compat
                               (mult (mult (inv_pos (plus one one) req_two_pos) eps) (mult (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z)))))
                               (mult (mult (inv_pos (plus one one) req_two_pos) eps) one)
                               (abs h) (abs h)
                               (req_mult_compat (mult (inv_pos (plus one one) req_two_pos) eps) (mult (inv_pos (plus one one) req_two_pos) eps) (mult (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z)))) one
                                  (req_refl (mult (inv_pos (plus one one) req_two_pos) eps))
                                  (req_trans (mult (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z)))) (mult (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)) one
                                     (mult_comm (inv_pos (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK) (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))))
                                     (inv_pos_correct (mult (plus (abs (rdf_df g dg z)) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))) (inv_pos (g z) (Hg z))) HK)))
                               (req_refl (abs h)))
                            (le_id_l
                               (mult (mult (mult (inv_pos (plus one one) req_two_pos) eps) one) (abs h))
                               (mult (mult (inv_pos (plus one one) req_two_pos) eps) (abs h))
                               (mult (mult (inv_pos (plus one one) req_two_pos) eps) (abs h))
                               (req_mult_compat (mult (mult (inv_pos (plus one one) req_two_pos) eps) one)
                                  (mult (inv_pos (plus one one) req_two_pos) eps)
                                  (abs h) (abs h)
                                  (mult_one (mult (inv_pos (plus one one) req_two_pos) eps))
                                  (req_refl (abs h)))
                               (le_refl (mult (mult (inv_pos (plus one one) req_two_pos) eps) (abs h))))))))). }
    assert (HB : le (abs (mult (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h))) (inv_pos (g z) (Hg z))))
                    (mult (mult (inv_pos (plus one one) req_two_pos) eps) (abs h))).
    { exact (le_id_l
                (abs (mult (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h))) (inv_pos (g z) (Hg z))))
                (mult (abs (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h)))) (inv_pos (g z) (Hg z)))
                (mult (mult (inv_pos (plus one one) req_two_pos) eps) (abs h))
                (lrdf_t_abs_eq (g z) (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h))) (Hg z))
                (le_trans
                   (mult (abs (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h)))) (inv_pos (g z) (Hg z)))
                   (mult (mult (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z)) (abs h))
                         (inv_pos (g z) (Hg z)))
                   (mult (mult (inv_pos (plus one one) req_two_pos) eps) (abs h))
                   (le_mult_compat (abs (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h))))
                      (mult (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z)) (abs h))
                      (inv_pos (g z) (Hg z)) (inv_pos_pos (g z) (Hg z)) (Hd2 h Hh_d1))
                   (le_id_l
                      (mult (mult (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z)) (abs h))
                            (inv_pos (g z) (Hg z)))
                      (mult (mult (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))
                                  (inv_pos (g z) (Hg z)))
                            (abs h))
                      (mult (mult (inv_pos (plus one one) req_two_pos) eps) (abs h))
                      (lrdf_mul_h_inv (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))
                         (abs h) (inv_pos (g z) (Hg z)))
                      (le_id_l
                         (mult (mult (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))
                                     (inv_pos (g z) (Hg z)))
                               (abs h))
                         (mult (mult (inv_pos (plus one one) req_two_pos) eps) (abs h))
                         (mult (mult (inv_pos (plus one one) req_two_pos) eps) (abs h))
                         (req_mult_compat
                            (mult (mult (mult (inv_pos (plus one one) req_two_pos) eps) (g z))
                                  (inv_pos (g z) (Hg z)))
                            (mult (inv_pos (plus one one) req_two_pos) eps)
                            (abs h) (abs h)
                            (lrdf_mul_inv_one (mult (inv_pos (plus one one) req_two_pos) eps) (g z)
                               (inv_pos (g z) (Hg z)) (inv_pos_correct (g z) (Hg z)))
                            (req_refl (abs h)))
                         (le_refl (mult (mult (inv_pos (plus one one) req_two_pos) eps) (abs h))))))). }
    exact (le_id_l
              (abs (plus (log (g (plus z h)) (Hg (plus z h)))
                         (opp (plus (log (g z) (Hg z)) (mult (mult (inv_pos (g z) (Hg z)) (rdf_df g dg z)) h)))))
              (abs (plus (plus (log (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))) H1t)
                               (opp (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))))
                         (mult (inv_pos (g z) (Hg z))
                               (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h))))))
              (mult eps (abs h))
              (req_abs_compat
                 (plus (log (g (plus z h)) (Hg (plus z h)))
                       (opp (plus (log (g z) (Hg z)) (mult (mult (inv_pos (g z) (Hg z)) (rdf_df g dg z)) h))))
                 (plus (plus (log (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))) H1t)
                             (opp (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))))
                       (mult (inv_pos (g z) (Hg z))
                             (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h)))))
                 HEq)
              (le_trans
                 (abs (plus (plus (log (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))) H1t)
                                  (opp (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))))
                            (mult (inv_pos (g z) (Hg z))
                                  (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h))))))
                 (plus (abs (plus (log (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))) H1t)
                                  (opp (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z))))))
                       (abs (mult (inv_pos (g z) (Hg z))
                                  (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h))))))
                 (mult eps (abs h))
                 (req_rdf_abs_triangle
                    (plus (log (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))) H1t)
                          (opp (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))))
                    (mult (inv_pos (g z) (Hg z))
                          (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h)))))
                 (le_trans
                    (plus (abs (plus (log (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))) H1t)
                                     (opp (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z))))))
                          (abs (mult (inv_pos (g z) (Hg z))
                                     (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h))))))
                    (plus (mult (mult (inv_pos (plus one one) req_two_pos) eps) (abs h))
                          (mult (mult (inv_pos (plus one one) req_two_pos) eps) (abs h)))
                    (mult eps (abs h))
                    (le_plus_compat (abs (plus (log (plus one (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z)))) H1t) (opp (mult (req_minus (g (plus z h)) (g z)) (inv_pos (g z) (Hg z))))))
                       (mult (mult (inv_pos (plus one one) req_two_pos) eps) (abs h))
                       (abs (mult (inv_pos (g z) (Hg z)) (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h)))))
                       (mult (mult (inv_pos (plus one one) req_two_pos) eps) (abs h)) HX2 (le_id_l (abs (mult (inv_pos (g z) (Hg z)) (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h))))) (abs (mult (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h))) (inv_pos (g z) (Hg z)))) (mult (mult (inv_pos (plus one one) req_two_pos) eps) (abs h))
                       (req_abs_compat (mult (inv_pos (g z) (Hg z)) (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h)))) (mult (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h))) (inv_pos (g z) (Hg z)))
                          (mult_comm (inv_pos (g z) (Hg z)) (req_minus (g (plus z h)) (plus (g z) (mult (rdf_df g dg z) h)))))
                       HB))
                    (le_id_l (plus (mult (mult (inv_pos (plus one one) req_two_pos) eps) (abs h))
                                   (mult (mult (inv_pos (plus one one) req_two_pos) eps) (abs h)))
                       (mult eps (abs h)) (mult eps (abs h))
                       (req_trans (plus (mult (mult (inv_pos (plus one one) req_two_pos) eps) (abs h))
                                        (mult (mult (inv_pos (plus one one) req_two_pos) eps) (abs h)))
                                  (plus (mult (inv_pos (plus one one) req_two_pos) (mult eps (abs h)))
                                        (mult (inv_pos (plus one one) req_two_pos) (mult eps (abs h))))
                                  (mult eps (abs h))
                                  (req_plus_compat (mult (mult (inv_pos (plus one one) req_two_pos) eps) (abs h))
                                     (mult (inv_pos (plus one one) req_two_pos) (mult eps (abs h)))
                                     (mult (mult (inv_pos (plus one one) req_two_pos) eps) (abs h))
                                     (mult (inv_pos (plus one one) req_two_pos) (mult eps (abs h)))
                                     (req_sym (mult (inv_pos (plus one one) req_two_pos) (mult eps (abs h)))
                                        (mult (mult (inv_pos (plus one one) req_two_pos) eps) (abs h))
                                        (mult_assoc (inv_pos (plus one one) req_two_pos) eps (abs h)))
                                     (req_sym (mult (inv_pos (plus one one) req_two_pos) (mult eps (abs h)))
                                        (mult (mult (inv_pos (plus one one) req_two_pos) eps) (abs h))
                                        (mult_assoc (inv_pos (plus one one) req_two_pos) eps (abs h))))
                                  (req_half_twice (mult eps (abs h)) req_two_pos))
                       (le_refl (mult eps (abs h))))))).
Defined.

End LRDF.

(* ====================================================================== *)
(* Section 3: the alternating-harmonic log-2 family in decidable Set form *)
(* ====================================================================== *)
(* The upstream order faces Qlt/Qle and the equality face == are lifted   *)
(* to the decidable Set forms QltT/QleT'/QeqT of S02; the constructive Q  *)
(* ring and order steps stay inside the proof bodies in Prop and are      *)
(* lifted at the faces by Qlt_to_QltT, Qle_to_QleT' and qeq_imp_qeqT.     *)

(* ---- term t_k := (-1)^k/(k+1) ---- *)
Definition l2e_term (k : nat) : Q :=
  q_pow (-1) k / (Z.of_nat (Datatypes.S k) # 1).

(* ---- partial sum S_n := the first n terms ---- *)
Fixpoint l2e_alt_partial (n : nat) : Q :=
  match n with
  | 0%nat => 0
  | Datatypes.S m => l2e_alt_partial m + l2e_term m
  end.

(* ---- magnitude m_k := 1/(k+1) (the closed form of |t_k|) ---- *)
Definition l2e_mag (k : nat) : Q := 1 / (Z.of_nat (Datatypes.S k) # 1).

(* ---- one-step gap S_{n+1} - S_n = t_n; two-step gap S_{n+2} - S_n =     *)
(* t_n + t_{n+1} ---- *)
Lemma l2e_gap1 : forall n : nat,
  QeqT (l2e_alt_partial (Datatypes.S n) - l2e_alt_partial n) (l2e_term n).
Proof.
  intro n. apply qeq_imp_qeqT. simpl. ring.
Defined.

Lemma l2e_gap2 : forall n : nat,
  QeqT (l2e_alt_partial (Datatypes.S (Datatypes.S n)) - l2e_alt_partial n)
       (l2e_term n + l2e_term (Datatypes.S n)).
Proof.
  intro n. apply qeq_imp_qeqT. simpl. ring.
Defined.

Lemma l2e_den_pos : forall k : nat, QltT 0 (Z.of_nat (Datatypes.S k) # 1).
Proof.
  intro k. apply Qlt_to_QltT.
  unfold Qlt. cbn [Qnum Qden].
  rewrite Z.mul_0_l, Z.mul_1_r.
  change (Z.of_nat (Datatypes.S k)) with (Z.pos (Pos.of_succ_nat k)).
  apply Pos2Z.pos_is_pos.
Defined.

(* ---- 1/d = /d bridge (Qdiv flattening) ---- *)
Lemma l2e_mag_inv : forall k : nat,
  QeqT (l2e_mag k) (/ (Z.of_nat (Datatypes.S k) # 1)).
Proof.
  intro k. apply qeq_imp_qeqT. unfold l2e_mag, Qdiv. apply Qmult_1_l.
Defined.

Lemma l2e_mag_pos : forall k : nat, QltT 0 (l2e_mag k).
Proof.
  intro k.
  apply Qlt_to_QltT.
  setoid_replace (l2e_mag k) with (/ (Z.of_nat (Datatypes.S k) # 1))
    by (apply (qeqT_imp_qeq _ _ (l2e_mag_inv k))).
  apply Qinv_lt_0_compat.
  exact (QltT_to_Qlt _ _ (l2e_den_pos k)).
Defined.

Lemma l2e_mag_nonneg : forall k : nat, QleT' 0 (l2e_mag k).
Proof.
  intro k.
  apply Qle_to_QleT'.
  apply (Qlt_le_weak 0 (l2e_mag k)).
  exact (QltT_to_Qlt _ _ (l2e_mag_pos k)).
Defined.

(* ---- strictly decreasing: m_{k+1} < m_k (reciprocal order reversal) ---- *)
Lemma l2e_mag_lt : forall k : nat, QltT (l2e_mag (Datatypes.S k)) (l2e_mag k).
Proof.
  intro k.
  apply Qlt_to_QltT.
  setoid_replace (l2e_mag (Datatypes.S k)) with (/ (Z.of_nat (Datatypes.S (Datatypes.S k)) # 1))
    by (apply (qeqT_imp_qeq _ _ (l2e_mag_inv (Datatypes.S k)))).
  setoid_replace (l2e_mag k) with (/ (Z.of_nat (Datatypes.S k) # 1))
    by (apply (qeqT_imp_qeq _ _ (l2e_mag_inv k))).
  apply (proj1 (Qinv_lt_contravar (Z.of_nat (Datatypes.S k) # 1)
                                  (Z.of_nat (Datatypes.S (Datatypes.S k)) # 1)
                                  (QltT_to_Qlt _ _ (l2e_den_pos k))
                                  (QltT_to_Qlt _ _ (l2e_den_pos (Datatypes.S k))))).
  unfold Qlt. cbn [Qnum Qden].
  rewrite (Znat.Nat2Z.inj_succ (Datatypes.S k)), !Z.mul_1_r.
  exact (Z.lt_succ_diag_r (Z.of_nat (Datatypes.S k))).
Defined.

(* ---- positive magnitude gap: m_k - m_{k+1} > 0 ---- *)
Lemma l2e_pair_diff_pos : forall k : nat,
  QltT 0 (l2e_mag k - l2e_mag (Datatypes.S k)).
Proof.
  intro k.
  apply Qlt_to_QltT.
  apply (proj1 (Qlt_minus_iff (l2e_mag (Datatypes.S k)) (l2e_mag k))).
  exact (QltT_to_Qlt _ _ (l2e_mag_lt k)).
Defined.

(* ---- magnitude antitone: N <= M implies m_M <= m_N ---- *)
Lemma l2e_mag_antitone : forall a b : nat, NatLe a b -> QleT' (l2e_mag b) (l2e_mag a).
Proof.
  intros a b Hab.
  pose proof (NatLe_drop a b Hab) as Hab'.
  destruct (Nat.eq_dec a b) as [Heq | Hne].
  - subst b. apply Qle_to_QleT'. apply Qle_refl.
  - assert (Hlt : (a < b)%nat) by lia.
    apply (qleT'_trans _ (/ (Z.of_nat (Datatypes.S b) # 1)) _).
    + apply q_eq_le.
      exact (qeqT_imp_qeq _ _ (l2e_mag_inv b)).
    + apply Qle_to_QleT'.
      apply Qlt_le_weak.
      setoid_replace (l2e_mag a) with (/ (Z.of_nat (Datatypes.S a) # 1))
        by (apply (qeqT_imp_qeq _ _ (l2e_mag_inv a))).
      apply (proj1 (Qinv_lt_contravar (Z.of_nat (Datatypes.S a) # 1)
                                      (Z.of_nat (Datatypes.S b) # 1)
                                      (QltT_to_Qlt _ _ (l2e_den_pos a))
                                      (QltT_to_Qlt _ _ (l2e_den_pos b)))).
      unfold Qlt. cbn [Qnum Qden]. rewrite !Znat.Nat2Z.inj_succ, !Z.mul_1_r.
      exact (proj1 (Z.succ_lt_mono (Z.of_nat a) (Z.of_nat b))
                   (proj1 (Znat.Nat2Z.inj_lt a b) Hlt)).
Defined.

(* ---- monotone step: m_{k+1} <= m_k ---- *)
Lemma l2e_mag_decr : forall k : nat, QleT' (l2e_mag (Datatypes.S k)) (l2e_mag k).
Proof.
  intro k. apply (l2e_mag_antitone k (Datatypes.S k)). apply NatLe_lift. lia.
Defined.

Lemma l2e_mag_decr_pos_step : forall n : nat,
  QleT' 0 (l2e_mag n - l2e_mag (Datatypes.S n)).
Proof.
  intro n.
  apply Qle_to_QleT'.
  apply (proj1 (Qle_minus_iff (l2e_mag (Datatypes.S n)) (l2e_mag n))).
  exact (QleT'_to_Qle _ _ (l2e_mag_decr n)).
Defined.

(* ---- term identity |t_k| = m_k ---- *)
Lemma l2e_term_abs : forall k : nat, QeqT (Qabs (l2e_term k)) (l2e_mag k).
Proof.
  intro k.
  apply qeq_imp_qeqT.
  unfold l2e_term, Qdiv.
  rewrite Qabs_Qmult.
  rewrite (qeqT_imp_qeq _ _ (sc_abs_sign k)).
  rewrite Qabs_Qinv.
  assert (Hd : Qabs (Z.of_nat (Datatypes.S k) # 1) ==
               (Z.of_nat (Datatypes.S k) # 1)).
  { apply Qabs_pos. apply (Qlt_le_weak 0 (Z.of_nat (Datatypes.S k) # 1)).
    exact (QltT_to_Qlt _ _ (l2e_den_pos k)). }
  rewrite Hd.
  unfold l2e_mag, Qdiv.
  ring.
Defined.

(* ---- pair decomposition t_k + t_{k+1} = (-1)^k * (m_k - m_{k+1}) ---- *)
Lemma l2e_pair_factor : forall k : nat,
  QeqT (l2e_term k + l2e_term (Datatypes.S k))
       (q_pow (-1) k * (l2e_mag k - l2e_mag (Datatypes.S k))).
Proof.
  intro k.
  apply qeq_imp_qeqT.
  unfold l2e_term, l2e_mag, Qdiv.
  rewrite (qeqT_imp_qeq _ _ (q_pow_succ (-1) k)).
  ring.
Defined.

(* ---- pair bound |t_k + t_{k+1}| = m_k - m_{k+1} ---- *)
Lemma l2e_pair_abs : forall k : nat,
  QeqT (Qabs (l2e_term k + l2e_term (Datatypes.S k)))
       (l2e_mag k - l2e_mag (Datatypes.S k)).
Proof.
  intro k.
  apply qeq_imp_qeqT.
  apply (Qeq_trans _ (Qabs (q_pow (-1) k * (l2e_mag k - l2e_mag (Datatypes.S k)))) _).
  - apply (Qabs_wd (l2e_term k + l2e_term (Datatypes.S k))
                   (q_pow (-1) k * (l2e_mag k - l2e_mag (Datatypes.S k)))).
    exact (qeqT_imp_qeq _ _ (l2e_pair_factor k)).
  - rewrite Qabs_Qmult.
    rewrite (qeqT_imp_qeq _ _ (sc_abs_sign k)).
    assert (Hd : Qabs (l2e_mag k - l2e_mag (Datatypes.S k)) ==
                 l2e_mag k - l2e_mag (Datatypes.S k)).
    { apply Qabs_pos.
      apply (Qlt_le_weak 0 (l2e_mag k - l2e_mag (Datatypes.S k))).
      exact (QltT_to_Qlt _ _ (l2e_pair_diff_pos k)). }
    rewrite Hd.
    ring.
Defined.

(* ---- boundary step: S_{2j} <= S_{2j+1} (gap = t_{2j} = m_{2j} > 0) ---- *)
Lemma l2e_boundary : forall j : nat,
  QleT' (l2e_alt_partial (2 * j)) (l2e_alt_partial (2 * j + 1)).
Proof.
  intro j.
  apply Qle_to_QleT'.
  assert (H1 : (2 * j + 1)%nat = Datatypes.S (2 * j)) by (exact (Nat.add_1_r (2 * j))).
  rewrite H1.
  assert (Hpos : Qle 0 (l2e_alt_partial (Datatypes.S (2 * j)) - l2e_alt_partial (2 * j))).
  { rewrite (qeqT_imp_qeq _ _ (l2e_gap1 (2 * j))).
    apply (Qle_trans _ (l2e_mag (2 * j)) _).
    - apply (Qlt_le_weak 0 (l2e_mag (2 * j))). exact (QltT_to_Qlt _ _ (l2e_mag_pos (2 * j))).
    - apply QleT'_to_Qle. apply q_eq_le.
      unfold l2e_term.
      rewrite (qeqT_imp_qeq _ _ (atan_sign_even j)).
      unfold l2e_mag, Qdiv.
      ring. }
  apply (proj2 (Qle_minus_iff (l2e_alt_partial (2 * j))
                              (l2e_alt_partial (Datatypes.S (2 * j))))).
  exact Hpos.
Defined.

(* ---- reverse boundary step: S_{2j} <= S_{2j-1} (trivial at j = 0 by the *)
(* nat truncation) ---- *)
Lemma l2e_boundary_rev : forall j : nat,
  QleT' (l2e_alt_partial (2 * j)) (l2e_alt_partial (2 * j - 1)).
Proof.
  intro j. destruct j as [| j'].
  - apply Qle_to_QleT'. apply Qle_refl.
  - replace (2 * Datatypes.S j')%nat with (2 * j' + 2)%nat by (exact (eq_sym (Nat.mul_succ_r 2 j'))).
    replace (2 * j' + 2 - 1)%nat with (2 * j' + 1)%nat by lia.
    replace (2 * j' + 2)%nat with (Datatypes.S (2 * j' + 1)) by (exact (eq_sym (Nat.add_succ_r (2 * j') 1))).
    assert (Hpos : Qle 0 (l2e_alt_partial (2 * j' + 1) -
                          l2e_alt_partial (Datatypes.S (2 * j' + 1)))).
    { assert (Hd : l2e_alt_partial (2 * j' + 1) -
                   l2e_alt_partial (Datatypes.S (2 * j' + 1)) ==
                   l2e_mag (2 * j' + 1)).
      { apply (Qeq_trans _ (- (l2e_term (2 * j' + 1))) _).
        - pose proof (qeqT_imp_qeq _ _ (l2e_gap1 (2 * j' + 1))) as Hg.
          rewrite <- Hg. ring.
        - unfold l2e_term.
          rewrite (qeqT_imp_qeq _ _ (atan_sign_odd j')).
          unfold l2e_mag, Qdiv.
          ring. }
      rewrite Hd. exact (QleT'_to_Qle _ _ (l2e_mag_nonneg (2 * j' + 1))). }
    apply Qle_to_QleT'.
    apply (proj2 (Qle_minus_iff (l2e_alt_partial (Datatypes.S (2 * j' + 1)))
                                (l2e_alt_partial (2 * j' + 1)))).
    exact Hpos.
Defined.

(* ---- even pair identity (pure algebra): t_{2j}+t_{2j+1} = m_{2j}-m_{2j+1} *)
Lemma l2e_even_pair_factor : forall j : nat,
  QeqT (l2e_mag (2 * j) - l2e_mag (Datatypes.S (2 * j)))
       (l2e_term (2 * j) + l2e_term (Datatypes.S (2 * j))).
Proof.
  intro j.
  apply qeq_imp_qeqT.
  unfold l2e_term, l2e_mag, Qdiv.
  rewrite (qeqT_imp_qeq _ _ (q_pow_succ (-1) (2 * j))).
  rewrite (qeqT_imp_qeq _ _ (atan_sign_even j)).
  ring.
Defined.

(* ---- even step: S_{2j} <= S_{2j+2} (gap = pair = m_{2j}-m_{2j+1} >= 0) ---- *)
Lemma l2e_even_step : forall j : nat,
  QleT' (l2e_alt_partial (2 * j)) (l2e_alt_partial (2 * j + 2)).
Proof.
  intro j.
  apply Qle_to_QleT'.
  assert (H2 : (2 * j + 2)%nat = Datatypes.S (Datatypes.S (2 * j))) by lia.
  rewrite H2.
  assert (Hpos : Qle 0 (l2e_alt_partial (Datatypes.S (Datatypes.S (2 * j))) -
                        l2e_alt_partial (2 * j))).
  { rewrite (qeqT_imp_qeq _ _ (l2e_gap2 (2 * j))).
    apply (Qle_trans _ (l2e_mag (2 * j) - l2e_mag (Datatypes.S (2 * j))) _).
    - exact (QleT'_to_Qle _ _ (l2e_mag_decr_pos_step (2 * j))).
    - apply QleT'_to_Qle. apply q_eq_le.
      exact (qeqT_imp_qeq _ _ (l2e_even_pair_factor j)). }
  apply (proj2 (Qle_minus_iff (l2e_alt_partial (2 * j))
                              (l2e_alt_partial (Datatypes.S (Datatypes.S (2 * j)))))).
  exact Hpos.
Defined.

(* ---- odd step: S_{2j+3} <= S_{2j+1} (reverse gap >= 0) ---- *)
Lemma l2e_odd_step : forall j : nat,
  QleT' (l2e_alt_partial (2 * j + 3)) (l2e_alt_partial (2 * j + 1)).
Proof.
  intro j.
  apply Qle_to_QleT'.
  assert (H3 : (2 * j + 3)%nat = Datatypes.S (Datatypes.S (2 * j + 1))) by lia.
  rewrite H3.
  assert (Hpos : Qle 0 (l2e_alt_partial (2 * j + 1) -
                        l2e_alt_partial (Datatypes.S (Datatypes.S (2 * j + 1))))).
  { assert (Hg : l2e_alt_partial (2 * j + 1) -
                 l2e_alt_partial (Datatypes.S (Datatypes.S (2 * j + 1))) ==
                 l2e_mag (2 * j + 1) - l2e_mag (Datatypes.S (2 * j + 1))).
    { pose proof (qeqT_imp_qeq _ _ (l2e_gap2 (2 * j + 1))) as Hfwd.
      assert (Hpf : l2e_term (2 * j + 1) + l2e_term (Datatypes.S (2 * j + 1)) ==
                    - (l2e_mag (2 * j + 1) - l2e_mag (Datatypes.S (2 * j + 1)))).
      { unfold l2e_term, l2e_mag, Qdiv.
        rewrite (qeqT_imp_qeq _ _ (q_pow_succ (-1) (2 * j + 1))).
        rewrite (qeqT_imp_qeq _ _ (atan_sign_odd j)).
        ring. }
      apply (Qeq_trans _ (- (l2e_term (2 * j + 1) + l2e_term (Datatypes.S (2 * j + 1)))) _).
      - rewrite <- Hfwd. ring.
      - rewrite Hpf. ring. }
    rewrite Hg.
    exact (QleT'_to_Qle _ _ (l2e_mag_decr_pos_step (2 * j + 1))). }
  apply (proj2 (Qle_minus_iff (l2e_alt_partial (Datatypes.S (Datatypes.S (2 * j + 1))))
                              (l2e_alt_partial (2 * j + 1)))).
  exact Hpos.
Defined.

(* ---- even column monotone (nondecreasing along d) ---- *)
Lemma l2e_even_mono : forall d j : nat,
  QleT' (l2e_alt_partial (2 * j)) (l2e_alt_partial (2 * (j + d))).
Proof.
  intros d j. induction d as [| d IH].
  - replace (2 * (j + 0))%nat with (2 * j)%nat by ring.
    apply Qle_to_QleT'. apply Qle_refl.
  - replace (2 * (j + Datatypes.S d))%nat with (2 * (j + d) + 2)%nat by (rewrite (Nat.add_succ_r j d); symmetry; apply Nat.mul_succ_r).
    apply (qleT'_trans _ (l2e_alt_partial (2 * (j + d))) _).
    + exact IH.
    + exact (l2e_even_step (j + d)).
Defined.

(* ---- odd column monotone (nonincreasing along d) ---- *)
Lemma l2e_odd_mono : forall d k : nat,
  QleT' (l2e_alt_partial (2 * (k + d) + 1)) (l2e_alt_partial (2 * k + 1)).
Proof.
  intros d k. induction d as [| d IH].
  - replace (2 * (k + 0) + 1)%nat with (2 * k + 1)%nat by ring.
    apply Qle_to_QleT'. apply Qle_refl.
  - replace (2 * (k + Datatypes.S d) + 1)%nat with (2 * (k + d) + 3)%nat by lia.
    apply (qleT'_trans _ (l2e_alt_partial (2 * (k + d) + 1)) _).
    + exact (l2e_odd_step (k + d)).
    + exact IH.
Defined.

(* ---- squeeze core: every even partial sum <= every odd partial sum ---- *)
Lemma l2e_even_le_odd : forall j k : nat,
  QleT' (l2e_alt_partial (2 * j)) (l2e_alt_partial (2 * k + 1)).
Proof.
  intros j k.
  destruct (le_lt_dec j k) as [Hjk | Hkj].
  - (* j <= k: even column up to 2k, then the boundary step *)
    replace (2 * k + 1)%nat with (2 * (j + (k - j)) + 1)%nat by lia.
    apply (qleT'_trans _ (l2e_alt_partial (2 * (j + (k - j)))) _).
    + exact (l2e_even_mono (k - j) j).
    + exact (l2e_boundary (j + (k - j))).
  - (* k < j: reverse boundary step, then the odd column down to 2k+1 *)
    apply (qleT'_trans _ (l2e_alt_partial (2 * j - 1)) _).
    + exact (l2e_boundary_rev j).
    + replace (2 * j - 1)%nat with (2 * (k + (j - k - 1)) + 1)%nat by lia.
      exact (l2e_odd_mono (j - k - 1) k).
Defined.

(* ---- explicit gap width: S_{2m+1} - S_{2m} = 1/(2m+1) ---- *)
Lemma l2e_parity_gap : forall m : nat,
  QeqT (l2e_alt_partial (2 * m + 1) - l2e_alt_partial (2 * m)) (l2e_mag (2 * m)).
Proof.
  intro m.
  apply qeq_imp_qeqT.
  assert (H1 : (2 * m + 1)%nat = Datatypes.S (2 * m)) by (exact (Nat.add_1_r (2 * m))).
  rewrite H1.
  rewrite (qeqT_imp_qeq _ _ (l2e_gap1 (2 * m))).
  unfold l2e_term.
  rewrite (qeqT_imp_qeq _ _ (atan_sign_even m)).
  unfold l2e_mag, Qdiv.
  ring.
Defined.

(* ====================================================================== *)
(* Leibniz tail bound: m <= n implies |S_n - S_m| <= m_m = 1/(m+1)        *)
(* ====================================================================== *)
Lemma l2e_tail_bound : forall m n : nat, NatLe m n ->
  QleT' (Qabs (l2e_alt_partial n - l2e_alt_partial m)) (l2e_mag m).
Proof.
  assert (Hgen : forall (d m n : nat), (m <= n)%nat -> (n - m)%nat = d ->
    Qle (Qabs (l2e_alt_partial n - l2e_alt_partial m)) (l2e_mag m)).
  { induction d as [d IH] using lt_wf_ind.
    intros m n Hmn Hd.
    destruct (Nat.leb (Datatypes.S (Datatypes.S m)) n) eqn:E2.
    - (* m + 2 <= n: triangle split, pair bound, induction at the lower base m+2 *)
      apply Nat.leb_le in E2.
      apply (Qle_trans _ (Qabs ((l2e_alt_partial n - l2e_alt_partial (Datatypes.S (Datatypes.S m))) +
                                (l2e_alt_partial (Datatypes.S (Datatypes.S m)) - l2e_alt_partial m))) _).
      + apply QleT'_to_Qle. apply q_eq_le.
        apply (Qabs_wd (l2e_alt_partial n - l2e_alt_partial m)
                       ((l2e_alt_partial n - l2e_alt_partial (Datatypes.S (Datatypes.S m))) +
                        (l2e_alt_partial (Datatypes.S (Datatypes.S m)) - l2e_alt_partial m))).
        ring.
      + apply (Qle_trans _ (Qabs (l2e_alt_partial n - l2e_alt_partial (Datatypes.S (Datatypes.S m))) +
                            Qabs (l2e_alt_partial (Datatypes.S (Datatypes.S m)) - l2e_alt_partial m)) _).
        * apply Qabs_triangle.
        * apply (Qle_trans _ (l2e_mag (Datatypes.S (Datatypes.S m)) +
                              (l2e_mag m - l2e_mag (Datatypes.S m))) _).
          -- apply Qplus_le_compat.
             ++ apply (IH (n - Datatypes.S (Datatypes.S m))%nat).
                ** lia.
                ** lia.
                ** reflexivity.
             ++ apply QleT'_to_Qle. apply q_eq_le.
                apply (Qeq_trans _ (Qabs (l2e_term m + l2e_term (Datatypes.S m))) _).
                ** apply (Qabs_wd (l2e_alt_partial (Datatypes.S (Datatypes.S m)) -
                                   l2e_alt_partial m)
                                  (l2e_term m + l2e_term (Datatypes.S m))).
                   exact (qeqT_imp_qeq _ _ (l2e_gap2 m)).
                ** exact (qeqT_imp_qeq _ _ (l2e_pair_abs m)).
          -- apply (Qle_trans _ (l2e_mag (Datatypes.S m) +
                                 (l2e_mag m - l2e_mag (Datatypes.S m))) _).
             ++ apply Qplus_le_compat.
                ** exact (QleT'_to_Qle _ _ (l2e_mag_decr (Datatypes.S m))).
                ** apply Qle_refl.
             ++ apply QleT'_to_Qle. apply q_eq_le. ring.
    - (* n <= S m: n = m or n = S m *)
      apply Nat.leb_gt in E2.
      destruct (Nat.eq_dec m n) as [Heq | Hne].
      + (* n = m: zero difference *)
        subst n.
        apply (Qle_trans _ 0 _).
        * apply QleT'_to_Qle. apply q_eq_le.
          apply (Qabs_wd (l2e_alt_partial m - l2e_alt_partial m) 0).
          ring.
        * exact (QleT'_to_Qle 0 _ (l2e_mag_nonneg m)).
      + (* n = S m: difference = |t_m| = m_m *)
        assert (Hn : n = Datatypes.S m) by lia.
        subst n.
        apply QleT'_to_Qle. apply q_eq_le.
        apply (Qeq_trans _ (Qabs (l2e_term m)) _).
        * apply (Qabs_wd (l2e_alt_partial (Datatypes.S m) - l2e_alt_partial m) (l2e_term m)).
          exact (qeqT_imp_qeq _ _ (l2e_gap1 m)).
        * exact (qeqT_imp_qeq _ _ (l2e_term_abs m)).
  }
  intros m n Hmn.
  apply Qle_to_QleT'.
  exact (Hgen (n - m)%nat m n (NatLe_drop m n Hmn) (eq_refl _)).
Defined.

(* ---- Set-face exit one: the two-sided bound at the closed-form magnitude ---- *)
Theorem l2e_alt_two_sided : forall m n : nat, NatLe m n ->
  QleT' (Qabs (l2e_alt_partial n - l2e_alt_partial m)) (1 / ((Z.of_nat m + 1) # 1)).
Proof.
  intros m n Hmn.
  apply Qle_to_QleT'.
  apply (Qle_trans _ (l2e_mag m) _).
  - exact (QleT'_to_Qle _ _ (l2e_tail_bound m n Hmn)).
  - assert (Hb : (Z.of_nat m + 1)%Z = Z.of_nat (Datatypes.S m)) by (exact (eq_trans (Z.add_1_r (Z.of_nat m)) (eq_sym (Znat.Nat2Z.inj_succ m)))).
    unfold l2e_mag. rewrite Hb. apply Qle_refl.
Defined.

(* ====================================================================== *)
(* Explicit modulus N := S(ceil(1/eps)) (Qceiling); the witness N is given *)
(* explicitly by Qround's Qceiling and is extractable                     *)
(* ====================================================================== *)
Definition l2e_modulus (eps : Q) : nat :=
  Datatypes.S (Z.to_nat (Qceiling (Qinv eps))).

Lemma l2e_modulus_bound : forall eps : Q, QltT 0 eps ->
  QltT (l2e_mag (l2e_modulus eps)) eps.
Proof.
  intros eps Heps.
  apply Qlt_to_QltT.
  assert (Hx0 : Qlt 0 (Qinv eps)) by (apply Qinv_lt_0_compat; exact (QltT_to_Qlt _ _ Heps)).
  assert (Hcq : Qle 0 (Qceiling (Qinv eps) # 1)).
  { apply (Qle_trans 0 (Qinv eps) (Qceiling (Qinv eps) # 1)).
    - apply (Qlt_le_weak 0 (Qinv eps)). exact Hx0.
    - apply Qle_ceiling. }
  assert (Hcpos : (0 <= Qceiling (Qinv eps))%Z).
  { unfold Qle in Hcq. cbn [Qnum Qden] in Hcq.
    rewrite Z.mul_0_l, Z.mul_1_r in Hcq. exact Hcq. }
  assert (Hstep : Qlt (Qinv eps) ((Z.succ (Qceiling (Qinv eps))) # 1)).
  { apply (Qle_lt_trans (Qinv eps) (Qceiling (Qinv eps) # 1)
                        ((Z.succ (Qceiling (Qinv eps))) # 1)).
    - apply Qle_ceiling.
    - unfold Qlt, Qle. cbn [Qnum Qden]. rewrite !Z.mul_1_r.
      exact (Z.lt_succ_diag_r (Qceiling (Qinv eps))). }
  assert (Hz : (Z.succ (Qceiling (Qinv eps)) = Z.of_nat (l2e_modulus eps))%Z)
    by (unfold l2e_modulus; lia).
  assert (Hmul : Qlt (Qinv eps * eps) ((Z.of_nat (l2e_modulus eps) # 1) * eps)).
  { apply (Qmult_lt_compat_r (Qinv eps) (Z.of_nat (l2e_modulus eps) # 1) eps (QltT_to_Qlt _ _ Heps)).
    rewrite <- Hz. exact Hstep. }
  assert (Hinv : Qinv eps * eps == 1%Q).
  { rewrite (Qmult_comm (Qinv eps) eps).
    apply Qmult_inv_r.
    intro Hzz.
    apply (Qlt_not_eq 0 eps (QltT_to_Qlt _ _ Heps)).
    exact (Qeq_sym _ _ Hzz). }
  rewrite Hinv in Hmul.
  setoid_replace ((Z.of_nat (l2e_modulus eps) # 1) * eps)
    with (eps * (Z.of_nat (l2e_modulus eps) # 1)) in Hmul by ring.
  assert (Hd1 : Qlt 0 (Z.of_nat (l2e_modulus eps) # 1)).
  { unfold Qlt. cbn [Qnum Qden]. rewrite Z.mul_0_l, Z.mul_1_r.
    assert (Hge : (1 <= Z.of_nat (l2e_modulus eps))%Z).
    { unfold l2e_modulus. rewrite Znat.Nat2Z.inj_succ.
      exact (proj1 (Z.succ_le_mono 0 (Z.of_nat (Z.to_nat (Qceiling (Qinv eps)))))
                   (Znat.Nat2Z.is_nonneg (Z.to_nat (Qceiling (Qinv eps))))). }
    apply (Z.lt_le_trans 0 1 (Z.of_nat (l2e_modulus eps)) (Pos2Z.pos_is_pos 1) Hge). }
  assert (Hd2 : QltT 0 (Z.of_nat (Datatypes.S (l2e_modulus eps)) # 1))
    by exact (l2e_den_pos (l2e_modulus eps)).
  assert (Hlt2 : Qlt (Z.of_nat (l2e_modulus eps) # 1)
                     (Z.of_nat (Datatypes.S (l2e_modulus eps)) # 1))
    by (unfold Qlt; cbn [Qnum Qden];
        rewrite Znat.Nat2Z.inj_succ, !Z.mul_1_r;
        exact (Z.lt_succ_diag_r (Z.of_nat (l2e_modulus eps)))).
  setoid_replace (l2e_mag (l2e_modulus eps))
    with (/ (Z.of_nat (Datatypes.S (l2e_modulus eps)) # 1))
    by (apply (qeqT_imp_qeq _ _ (l2e_mag_inv (l2e_modulus eps)))).
  apply (Qle_lt_trans _ (/ (Z.of_nat (l2e_modulus eps) # 1)) _).
  - apply Qlt_le_weak.
    apply (proj1 (Qinv_lt_contravar (Z.of_nat (l2e_modulus eps) # 1)
                                    (Z.of_nat (Datatypes.S (l2e_modulus eps)) # 1)
                                    Hd1 (QltT_to_Qlt _ _ Hd2))).
    exact Hlt2.
  - apply Qlt_shift_inv_r.
    + exact Hd1.
    + exact Hmul.
Defined.

(* ---- Set-face exit three: the sigT Cauchy modulus (N = ceil(1/eps)+1,   *)
(* explicit and extractable) ---- *)
Theorem l2e_cauchy_modulus : forall eps : Q, QltT 0 eps ->
  sigT (fun N : nat => forall m n : nat, NatLe N m -> NatLe N n ->
    QltT (Qabs (l2e_alt_partial n - l2e_alt_partial m)) eps).
Proof.
  intros eps Heps.
  assert (Hlt : Qlt 0 eps) by exact (QltT_to_Qlt _ _ Heps).
  exists (l2e_modulus eps).
  intros m n HNm HNn.
  apply Qlt_to_QltT.
  destruct (Nat.leb m n) eqn:E.
  - (* m <= n: |S_n - S_m| <= m_m <= m_N < eps *)
    apply Nat.leb_le in E.
    apply (Qle_lt_trans _ (l2e_mag (l2e_modulus eps)) _).
    + apply (Qle_trans _ (l2e_mag m) _).
      * exact (QleT'_to_Qle _ _ (l2e_tail_bound m n (NatLe_lift m n E))).
      * exact (QleT'_to_Qle _ _ (l2e_mag_antitone (l2e_modulus eps) m HNm)).
    + exact (QltT_to_Qlt _ _ (l2e_modulus_bound eps Heps)).
  - (* n < m: the Qabs_Qminus fold replays the chain at n *)
    apply Nat.leb_gt in E.
    apply (Qle_lt_trans _ (l2e_mag (l2e_modulus eps)) _).
    + apply (Qle_trans _ (l2e_mag n) _).
      * rewrite Qabs_Qminus.
        assert (Hle2 : (n <= m)%nat) by lia.
        exact (QleT'_to_Qle _ _ (l2e_tail_bound n m (NatLe_lift n m Hle2))).
      * exact (QleT'_to_Qle _ _ (l2e_mag_antitone (l2e_modulus eps) n HNn)).
    + exact (QltT_to_Qlt _ _ (l2e_modulus_bound eps Heps)).
Defined.

(* ====================================================================== *)
(* Section 4: the LogZ wall faces (the fourth wall face, in theorem form) *)
(* ====================================================================== *)

(* ====================================================================== *)
(* Part 1: Q-layer bridges (decidable Set faces; lra closes the linear    *)
(* steps with nonlinear monomials abstracted as atoms)                    *)
(* ====================================================================== *)

Lemma lgz_q_pos_half : QltT 0 (1#2).
Proof.
  apply Qlt_to_QltT.
  apply (proj2 (Qlt_alt 0 (1#2))).
  exact (@eq_refl comparison Lt).
Defined.

Lemma lgz_q_pos_quarter : QltT 0 (1#4).
Proof.
  apply Qlt_to_QltT.
  apply (proj2 (Qlt_alt 0 (1#4))).
  exact (@eq_refl comparison Lt).
Defined.

Lemma lgz_q_pos_quarterT : QltT 0 (1#4).
Proof.
  exact lgz_q_pos_quarter.
Defined.

Lemma lgz_q_abs_lt_bounds_ub : forall a b : Q,
  QltT 0 b -> QltT (Qabs a) b -> QltT a b.
Proof.
  intros a b Hb0 H.
  apply QltT_to_Qlt in Hb0. apply QltT_to_Qlt in H.
  apply Qlt_to_QltT.
  destruct (Qlt_le_dec 0 a) as [Hpos | Hneg].
  - rewrite (Qabs_pos a (Qlt_le_weak _ _ Hpos)) in H.
    exact H.
  - rewrite (Qabs_neg a Hneg) in H.
    lra.
Defined.

Lemma lgz_q_abs_lt_bounds_lb : forall a b : Q,
  QltT 0 b -> QltT (Qabs a) b -> QltT (- b) a.
Proof.
  intros a b Hb0 H.
  apply QltT_to_Qlt in Hb0. apply QltT_to_Qlt in H.
  apply Qlt_to_QltT.
  destruct (Qlt_le_dec 0 a) as [Hpos | Hneg].
  - rewrite (Qabs_pos a (Qlt_le_weak _ _ Hpos)) in H.
    lra.
  - rewrite (Qabs_neg a Hneg) in H.
    lra.
Defined.

(* QeqT transport of the strict order (used to re-anchor projection faces) *)
Lemma lgz_qltT_eq_compat_r : forall x y z : Q, QeqT y z -> QltT x y -> QltT x z.
Proof.
  intros x y z Hyz Hxy.
  apply Qlt_to_QltT.
  apply (Qlt_le_trans x y z).
  - exact (QltT_to_Qlt _ _ Hxy).
  - apply QleT'_to_Qle. apply q_eq_le. exact (qeqT_imp_qeq _ _ Hyz).
Defined.

Lemma lgz_qlt_shift : forall u u' w : Q, QeqT u u' -> QltT u w -> QltT u' w.
Proof.
  intros u u' w Huu H.
  apply Qlt_to_QltT.
  apply (Qle_lt_trans u' u w).
  - apply QleT'_to_Qle. apply q_eq_le.
    apply Qeq_sym.
    exact (qeqT_imp_qeq _ _ Huu).
  - exact (QltT_to_Qlt _ _ H).
Defined.

Lemma lgz_qlt_shift2_r : forall w u u' : Q, QeqT u u' -> QltT w u -> QltT w u'.
Proof.
  intros w u u' Huu H.
  apply Qlt_to_QltT.
  apply (Qlt_le_trans w u u').
  - exact (QltT_to_Qlt _ _ H).
  - apply QleT'_to_Qle. apply q_eq_le.
    exact (qeqT_imp_qeq _ _ Huu).
Defined.

Lemma lgz_qlt_abs_shift : forall a a' w : Q,
  QeqT a a' -> QltT (Qabs a) w -> QltT (Qabs a') w.
Proof.
  intros a a' w Haa H.
  apply Qlt_to_QltT.
  apply (Qle_lt_trans (Qabs a') (Qabs a) w).
  - apply QleT'_to_Qle. apply q_eq_le.
    exact (qeqT_imp_qeq _ _ (q_abs_congr a' a (qeqT_imp_qeq _ _ (dyd_qeqT_sym _ _ Haa)))).
  - exact (QltT_to_Qlt _ _ H).
Defined.

Lemma lgz_qlt_shift_r : forall w u u' : Q,
  QeqT u u' -> QltT w (Qabs u) -> QltT w (Qabs u').
Proof.
  intros w u u' Huu H.
  apply Qlt_to_QltT.
  apply (Qlt_le_trans w (Qabs u) (Qabs u')).
  - exact (QltT_to_Qlt _ _ H).
  - apply QleT'_to_Qle. apply q_eq_le.
    exact (qeqT_imp_qeq _ _ (q_abs_congr u u' (qeqT_imp_qeq _ _ Huu))).
Defined.

(* decode closure (lt arm): eps > 0, eps < 1 - a, |a - (1-b)| < eps/2      *)
(* imply eps/2 < b                                                        *)
Lemma lgz_q_decode_lt : forall eps a b : Q,
  QltT 0 eps -> QltT eps (1 - a) ->
  QltT (Qabs (a - (1 - b))) (eps * (1#2)) ->
  QltT (eps * (1#2)) b.
Proof.
  intros eps a b Heps H1 H2.
  apply QltT_to_Qlt in Heps. apply QltT_to_Qlt in H1. apply QltT_to_Qlt in H2.
  apply Qlt_to_QltT.
  destruct (Qlt_le_dec 0 (a - (1 - b))) as [Hp | Hn].
  - rewrite (Qabs_pos _ (Qlt_le_weak _ _ Hp)) in H2.
    lra.
  - rewrite (Qabs_neg _ Hn) in H2.
    lra.
Defined.

(* decode closure (eq arm): |a - (1-b)| < del/2 and |a - 1| < del/2        *)
(* imply |0 - b| < del                                                    *)
Lemma lgz_q_decode_eq : forall del a b : Q,
  QltT (Qabs (a - (1 - b))) (del * (1#2)) ->
  QltT (Qabs (a - 1)) (del * (1#2)) ->
  QltT (Qabs (0 - b)) del.
Proof.
  intros del a b H1 H2.
  apply QltT_to_Qlt in H1. apply QltT_to_Qlt in H2.
  apply (lgz_qlt_abs_shift (((1 - b) + (- a)) + (a - 1)) (0 - b) del).
  - apply qeq_imp_qeqT.
    ring.
  - apply Qlt_to_QltT.
    apply (Qle_lt_trans (Qabs (((1 - b) + (- a)) + (a - 1)))
             (Qabs ((1 - b) + (- a)) + Qabs (a - 1)) del).
    + apply Qabs_triangle.
    + assert (H1' : Qlt (Qabs ((1 - b) + (- a))) (del * (1#2))).
      { apply (Qle_lt_trans (Qabs ((1 - b) + (- a)))
                 (Qabs (a - (1 - b))) (del * (1#2))).
        - apply QleT'_to_Qle. apply q_eq_le.
          assert (Hxy : (1 - b) + (- a) == - (a - (1 - b))) by ring.
          rewrite <- (Qabs_opp (a - (1 - b))).
          exact (qeqT_imp_qeq _ _ (q_abs_congr _ _ Hxy)).
        - exact H1. }
      lra.
Defined.

(* ====================================================================== *)
(* Part 2: Real-layer bridges and the half machine lgz_half               *)
(* ====================================================================== *)

(* le + lt splice *)
Lemma lgz_le_lt_trans : forall x y z : Real,
  real_le x y -> real_lt y z -> real_lt x z.
Proof.
  intros x y z Hle Hlt.
  destruct Hle as [Hlt' | Heq].
  - exact (real_lt_trans x y z Hlt' Hlt).
  - exact (real_eq_lt_lt x y z Heq Hlt).
Defined.

(* half := 1/(1+1) (positivity certificate embedded) *)
Definition lgz_half : Real :=
  real_inv_pos (real_plus real_one real_one)
    (real_plus_positive real_one real_one real_lt_zero_one real_lt_zero_one).

Lemma lgz_half_eq :
  real_eq (real_mult (real_plus real_one real_one) lgz_half) real_one.
Proof.
  exact (real_inv_pos_correct (real_plus real_one real_one)
           (real_plus_positive real_one real_one real_lt_zero_one real_lt_zero_one)).
Defined.

(* half < 1 with gap 3/8 *)
Lemma lgz_half_lt_one : real_lt lgz_half real_one.
Proof.
  exists (3#8). split.
  - apply Qlt_to_QltT.
    apply (proj2 (Qlt_alt 0 (3#8))).
    reflexivity.
  - destruct (lgz_half_eq (1#4) lgz_q_pos_quarterT) as [N HN].
    exists N. intros m Hm.
    pose proof (HN m Hm) as HNb.
    assert (Htrans : QltT (Qabs ((1 + 1) * projT1 lgz_half m - 1)) (1#4)).
    { apply (lgz_qlt_abs_shift (projT1 (real_mult (real_plus real_one real_one) lgz_half) m
                                  - projT1 real_one m)
                               ((1 + 1) * projT1 lgz_half m - 1) (1#4)).
      - apply qeq_imp_qeqT.
        assert (Hone : projT1 real_one m == 1) by reflexivity.
        rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus real_one real_one) lgz_half m)).
        rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one real_one m)).
        rewrite Hone.
        ring.
      - exact HNb. }
    pose proof (QltT_to_Qlt _ _
                  (lgz_q_abs_lt_bounds_ub ((1 + 1) * projT1 lgz_half m - 1)
                     (1#4) lgz_q_pos_quarter Htrans)) as Hub.
    assert (Hb2 : (1 + 1) * projT1 lgz_half m < (5#4)) by lra.
    assert (Hb3 : projT1 lgz_half m < (5#8)).
    { assert (Hm1 : ((1 + 1) * projT1 lgz_half m) * (1#2) < (5#4) * (1#2))
        by (apply (Qmult_lt_compat_r _ _ (1#2));
            [apply (proj2 (Qlt_alt 0 (1#2))); reflexivity | exact Hb2]).
      assert (Hm2 : ((1 + 1) * projT1 lgz_half m) * (1#2)
                    == projT1 lgz_half m) by ring.
      rewrite Hm2 in Hm1.
      assert (Hm3 : (5#4) * (1#2) == (5#8)) by ring.
      rewrite Hm3 in Hm1.
      exact Hm1. }
    assert (Hone : projT1 real_one m == 1) by reflexivity.
    apply Qlt_to_QltT.
    rewrite Hone.
    lra.
Defined.

(* uniform 5/8 upper bound on the half projections (event form) *)
Lemma lgz_half_eventual_ub :
  sigT (fun N : nat => forall m : nat, NatLe N m ->
    QltT (projT1 lgz_half m) (5#8)).
Proof.
  destruct (lgz_half_eq (1#4) lgz_q_pos_quarterT) as [Nv HNv].
  exists Nv. intros m Hm.
  pose proof (HNv m Hm) as Hb.
  assert (Htrans : QltT (Qabs ((1 + 1) * projT1 lgz_half m - 1)) (1#4)).
  { apply (lgz_qlt_abs_shift (projT1 (real_mult (real_plus real_one real_one) lgz_half) m
                                - projT1 real_one m)
                             ((1 + 1) * projT1 lgz_half m - 1) (1#4)).
    - apply qeq_imp_qeqT.
      assert (Hone : projT1 real_one m == 1) by reflexivity.
      rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus real_one real_one) lgz_half m)).
      rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one real_one m)).
      rewrite Hone.
      ring.
    - exact Hb. }
  pose proof (QltT_to_Qlt _ _
                (lgz_q_abs_lt_bounds_ub ((1 + 1) * projT1 lgz_half m - 1)
                   (1#4) lgz_q_pos_quarter Htrans)) as Hub.
  assert (H1 : (1 + 1) * projT1 lgz_half m < (5#4)) by lra.
  assert (H1b : ((1 + 1) * projT1 lgz_half m) * (1#2) < (5#4) * (1#2)).
  { apply (Qmult_lt_compat_r ((1 + 1) * projT1 lgz_half m) (5#4) (1#2)).
    - apply (proj2 (Qlt_alt 0 (1#2))).
      reflexivity.
    - exact H1. }
  assert (H2 : ((1 + 1) * projT1 lgz_half m) * (1#2)
               == projT1 lgz_half m) by ring.
  rewrite H2 in H1b.
  assert (H3 : (5#4) * (1#2) == (5#8)) by ring.
  rewrite H3 in H1b.
  exact (Qlt_to_QltT _ _ H1b).
Defined.

(* eps/2 < eps (strict, eps > 0) *)
Lemma lgz_half_lt_eps : forall eps : Real,
  real_lt real_zero eps -> real_lt (real_mult eps lgz_half) eps.
Proof.
  intros eps Heps.
  apply (real_lt_eq_lt (real_mult eps lgz_half) (real_mult eps real_one) eps).
  - exact (real_mult_lt_compat_l lgz_half real_one eps lgz_half_lt_one Heps).
  - exact (real_mult_one eps).
Defined.

(* (1 + eps/2) < (1 + eps) *)
Lemma lgz_one_half_lt_one : forall eps : Real,
  real_lt real_zero eps ->
  real_lt (real_plus real_one (real_mult eps lgz_half)) (real_plus real_one eps).
Proof.
  intros eps Heps.
  apply (real_lt_eq_lt (real_plus real_one (real_mult eps lgz_half))
           (real_plus eps real_one)
           (real_plus real_one eps)).
  - exact (real_eq_lt_lt (real_plus real_one (real_mult eps lgz_half))
             (real_plus (real_mult eps lgz_half) real_one)
             (real_plus eps real_one)
             (real_plus_comm real_one (real_mult eps lgz_half))
             (real_lt_plus_compat_lt_le (real_mult eps lgz_half) eps real_one
                real_one (lgz_half_lt_eps eps Heps) (real_le_refl real_one))).
  - exact (real_plus_comm eps real_one).
Defined.

(* ====================================================================== *)
(* Part 3: the concrete wall statement face (the exact Z <= 1 shape)      *)
(* ====================================================================== *)

Definition lgz_LogZWall : Set :=
  forall (n : nat) (p r : nat -> Real) (eta : Real)
    (Hp : forall i : nat, real_lt real_zero (p i))
    (Hr : forall i : nat, real_lt real_zero (r i))
    (Hnp : real_eq (real_list_sum nat p (List.seq 0 n)) real_one)
    (Hnr : real_eq (real_list_sum nat r (List.seq 0 n)) real_one)
    (Heta : real_lt real_zero eta) (Hetale : real_le eta real_one),
  real_le (real_interp_Z n p r eta Hp Hr) real_one.

(* ====================================================================== *)
(* Part 4: the generic mechanism section (main piece)                     *)
(* ====================================================================== *)

Section LogZMechanism.

Variable ZWf : Real -> Real.

(* Slot: carrier encoding - the 1 - x^2 shape of any x encodes into the    *)
(* ZWf range.  The per-point positivity of the family is not consumed by   *)
(* the Z-form forward direction and stays out of the section.              *)
Hypothesis lgmech_carr : forall x : Real,
  sigT (fun xi : Real =>
    real_eq (ZWf xi) (real_plus real_one (real_opp (real_mult x x)))).

(* generic wall plain-le form implies SqWall (both decode arms transparent) *)
Theorem lgmech_wall_zle :
  (forall x : Real, real_le (ZWf x) real_one) -> SqWall.
Proof.
  intros Hwall x.
  destruct (lgmech_carr x) as [xi Heq].
  destruct (Hwall xi) as [Hlt | Heq1].
  - (* left arm: ZWf xi < 1 with gap eps gives x*x a gap (delta := eps/2) *)
    apply inl.
    destruct Hlt as [eps [Heps [N HN]]].
    assert (Hq2 : QltT 0 (eps * (1#2))).
    { apply Qlt_to_QltT.
      assert (H0 : 0 * (1#2) < eps * (1#2))
        by (apply Qmult_lt_compat_r;
            [exact (QltT_to_Qlt _ _ lgz_q_pos_half) | exact (QltT_to_Qlt _ _ Heps)]).
      rewrite Qmult_0_l in H0.
      exact H0. }
    destruct (Heq (eps * (1#2)) Hq2) as [N2 HN2].
    exists (eps * (1#2)). split.
    + exact Hq2.
    + exists (Nat.max N N2). intros n Hn.
      assert (Hmn : NatLe N n).
      { apply NatLe_lift.
        pose proof (NatLe_drop _ _ Hn) as Hdn.
        lia. }
      assert (Hmn2 : NatLe N2 n).
      { apply NatLe_lift.
        pose proof (NatLe_drop _ _ Hn) as Hdn.
        lia. }
      assert (Hone : projT1 real_one n == 1) by reflexivity.
      assert (H1 : QltT eps (1 - projT1 (ZWf xi) n)).
      { pose proof (HN n Hmn) as HNn.
        apply (lgz_qlt_shift2_r eps (projT1 real_one n - projT1 (ZWf xi) n)
                 (1 - projT1 (ZWf xi) n)).
        - apply qeq_imp_qeqT.
          rewrite Hone.
          ring.
        - exact HNn. }
      assert (H2 : QltT (Qabs (projT1 (ZWf xi) n
                                - (1 - projT1 x n * projT1 x n)))
                       (eps * (1#2))).
      { pose proof (HN2 n Hmn2) as HN2n.
        apply (lgz_qlt_abs_shift
                 (projT1 (ZWf xi) n
                    - (projT1 (real_plus real_one
                                 (real_opp (real_mult x x))) n))
                 (projT1 (ZWf xi) n
                    - (1 - projT1 x n * projT1 x n))
                 (eps * (1#2))).
        - apply qeq_imp_qeqT.
          rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_opp (real_mult x x)) n)).
          rewrite (qeqT_imp_qeq _ _ (real_opp_proj (real_mult x x) n)).
          rewrite (qeqT_imp_qeq _ _ (real_mult_proj x x n)).
          rewrite Hone.
          ring.
        - exact HN2n. }
      assert (Hfin : QltT (eps * (1#2)) (projT1 x n * projT1 x n))
        by (apply (lgz_q_decode_lt eps (projT1 (ZWf xi) n)
                     (projT1 x n * projT1 x n) Heps H1 H2)).
      apply (lgz_qlt_shift2_r (eps * (1#2))
               (projT1 x n * projT1 x n)
               (projT1 (real_mult x x) n - projT1 real_zero n)).
      * apply qeq_imp_qeqT.
        rewrite (qeqT_imp_qeq _ _ (real_mult_proj x x n)).
        assert (Hz0 : projT1 real_zero n == 0) by reflexivity.
        rewrite Hz0.
        ring.
      * exact Hfin.
  - (* right arm: ZWf xi == 1 implies x*x pointwise vanishing (tolerance      *)
    (* halving + triangle) *)
    apply inr.
    intros del Hdel.
    assert (Hq2 : QltT 0 (del * (1#2))).
    { apply Qlt_to_QltT.
      assert (H0 : 0 * (1#2) < del * (1#2))
        by (apply Qmult_lt_compat_r;
            [exact (QltT_to_Qlt _ _ lgz_q_pos_half) | exact (QltT_to_Qlt _ _ Hdel)]).
      rewrite Qmult_0_l in H0.
      exact H0. }
    destruct (Heq (del * (1#2)) Hq2) as [N1 HN1].
    destruct (Heq1 (del * (1#2)) Hq2) as [N2 HN2].
    exists (Nat.max N1 N2). intros n Hn.
    assert (Hmn1 : NatLe N1 n).
    { apply NatLe_lift.
      pose proof (NatLe_drop _ _ Hn) as Hdn.
      lia. }
    assert (Hmn2 : NatLe N2 n).
    { apply NatLe_lift.
      pose proof (NatLe_drop _ _ Hn) as Hdn.
      lia. }
    assert (Hone : projT1 real_one n == 1) by reflexivity.
    assert (H1r : QltT (Qabs (projT1 (ZWf xi) n
                                - (1 - projT1 x n * projT1 x n)))
                       (del * (1#2))).
    { pose proof (HN1 n Hmn1) as HN1n.
      apply (lgz_qlt_abs_shift
               (projT1 (ZWf xi) n
                  - (projT1 (real_plus real_one
                               (real_opp (real_mult x x))) n))
               (projT1 (ZWf xi) n
                  - (1 - projT1 x n * projT1 x n))
               (del * (1#2))).
      - apply qeq_imp_qeqT.
        rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one (real_opp (real_mult x x)) n)).
        rewrite (qeqT_imp_qeq _ _ (real_opp_proj (real_mult x x) n)).
        rewrite (qeqT_imp_qeq _ _ (real_mult_proj x x n)).
        rewrite Hone.
        ring.
      - exact HN1n. }
    assert (H2r : QltT (Qabs (projT1 (ZWf xi) n - 1)) (del * (1#2))).
    { pose proof (HN2 n Hmn2) as HN2n.
      apply (lgz_qlt_abs_shift
               (projT1 (ZWf xi) n - projT1 real_one n)
               (projT1 (ZWf xi) n - 1)
               (del * (1#2))).
      - apply qeq_imp_qeqT.
        rewrite Hone.
        ring.
      - exact HN2n. }
    apply (lgz_qlt_abs_shift (0 - projT1 x n * projT1 x n)
             (projT1 real_zero n - projT1 (real_mult x x) n) del).
    * apply qeq_imp_qeqT.
      rewrite (qeqT_imp_qeq _ _ (real_mult_proj x x n)).
      assert (Hz0 : projT1 real_zero n == 0) by reflexivity.
      rewrite Hz0.
      ring.
    * exact (lgz_q_decode_eq del (projT1 (ZWf xi) n)
               (projT1 x n * projT1 x n) H1r H2r).
Defined.

(* main piece: the generic wall plain-le form implies restricted LPO *)
Theorem lgz_log_z_wall_lpo :
  (forall x : Real, real_le (ZWf x) real_one) -> rLPO.
Proof.
  intros Hwall.
  exact (lpn_forward (lgmech_wall_zle Hwall)).
Defined.

End LogZMechanism.

(* ====================================================================== *)
(* Part 5: the diagonal double-argument slot (r := p implies Z == 1 and   *)
(* left-arm extinction)                                                   *)
(* ====================================================================== *)

(* pointwise power split: p^(1-eta) * p^eta = p (exp additivity + exp-wd   *)
(* + the distributive ring chain) *)
Lemma lgz_pow_split : forall (y : Real) (Hy : real_lt real_zero y) (eta : Real),
  real_eq (real_mult (real_pow_pos y (real_plus real_one (real_opp eta)) Hy)
                     (real_pow_pos y eta Hy))
            y.
Proof.
  intros y Hy eta.
  unfold real_pow_pos.
  apply (real_eq_trans
           (real_mult (cauchy_real_exp
                          (real_mult (real_plus real_one (real_opp eta)) (cw_log y Hy)))
                      (cauchy_real_exp (real_mult eta (cw_log y Hy))))
           (cauchy_real_exp
              (real_plus
                 (real_mult (real_plus real_one (real_opp eta)) (cw_log y Hy))
                 (real_mult eta (cw_log y Hy))))
           y).
  - apply real_eq_sym.
    exact (cauchy_real_exp_plus
             (real_mult (real_plus real_one (real_opp eta)) (cw_log y Hy))
             (real_mult eta (cw_log y Hy))).
  - apply (real_eq_trans
             (cauchy_real_exp
                (real_plus
                   (real_mult (real_plus real_one (real_opp eta)) (cw_log y Hy))
                   (real_mult eta (cw_log y Hy))))
             (cauchy_real_exp
                (real_mult (cw_log y Hy)
                   (real_plus (real_plus real_one (real_opp eta)) eta)))
             y).
    + apply cauchy_real_exp_wd.
      apply (real_eq_trans
               (real_plus
                  (real_mult (real_plus real_one (real_opp eta)) (cw_log y Hy))
                  (real_mult eta (cw_log y Hy)))
               (real_plus
                  (real_mult (cw_log y Hy) (real_plus real_one (real_opp eta)))
                  (real_mult (cw_log y Hy) eta))
               (real_mult (cw_log y Hy)
                  (real_plus (real_plus real_one (real_opp eta)) eta))).
      * apply (RealSetoid.real_eq_plus_compat
                 (real_mult (real_plus real_one (real_opp eta)) (cw_log y Hy))
                 (real_mult eta (cw_log y Hy))
                 (real_mult (cw_log y Hy) (real_plus real_one (real_opp eta)))
                 (real_mult (cw_log y Hy) eta)).
        -- exact (real_mult_comm (real_plus real_one (real_opp eta)) (cw_log y Hy)).
        -- exact (real_mult_comm eta (cw_log y Hy)).
      * exact (real_eq_sym _ _ (real_distrib (cw_log y Hy)
                    (real_plus real_one (real_opp eta)) eta)).
    + apply (real_eq_trans
               (cauchy_real_exp
                  (real_mult (cw_log y Hy)
                     (real_plus (real_plus real_one (real_opp eta)) eta)))
               (cauchy_real_exp (cw_log y Hy))
               y).
      * apply cauchy_real_exp_wd.
        apply (real_eq_trans
                 (real_mult (cw_log y Hy)
                    (real_plus (real_plus real_one (real_opp eta)) eta))
                 (real_mult (cw_log y Hy) real_one)
                 (cw_log y Hy)).
        -- apply (RealSetoid.real_eq_mult_compat
                   (cw_log y Hy)
                   (real_plus (real_plus real_one (real_opp eta)) eta)
                   (cw_log y Hy) real_one).
          ++ exact (real_eq_refl (cw_log y Hy)).
          ++ destruct eta as [e He].
             apply real_eq_of_zero_diff.
             intro k.
             apply qeq_imp_qeqT.
             simpl.
             ring.
        -- exact (real_mult_one (cw_log y Hy)).
      * exact (cw_log_exp_right y Hy).
Defined.

(* diagonal unit slot: r := p implies Z == 1 *)
Lemma lgz_diag_one : forall (n : nat) (p : nat -> Real) (eta : Real)
    (Hp : forall i : nat, real_lt real_zero (p i))
    (Hnp : real_eq (real_list_sum nat p (List.seq 0 n)) real_one),
  real_eq (real_interp_Z n p p eta Hp Hp) real_one.
Proof.
  intros n p eta Hp Hnp.
  unfold real_interp_Z.
  apply (real_eq_trans
           (real_list_sum nat
              (fun i : nat => real_mult
                 (real_pow_pos (p i) (real_plus real_one (real_opp eta)) (Hp i))
                 (real_pow_pos (p i) eta (Hp i)))
              (List.seq 0 n))
           (real_list_sum nat p (List.seq 0 n))
           real_one).
  - apply real_list_sum_ext.
    intro i.
    exact (lgz_pow_split (p i) (Hp i) eta).
  - exact Hnp.
Defined.

(* diagonal left-arm extinction: at r := p the strict Z < 1 arm is refuted *)
Lemma lgz_diag_no_gap : forall (n : nat) (p : nat -> Real) (eta : Real)
    (Hp : forall i : nat, real_lt real_zero (p i))
    (Hnp : real_eq (real_list_sum nat p (List.seq 0 n)) real_one),
  real_lt (real_interp_Z n p p eta Hp Hp) real_one -> forall A : Set, A.
Proof.
  intros n p eta Hp Hnp Hlt A.
  destruct (real_lt_not_eq (real_interp_Z n p p eta Hp Hp) real_one
              Hlt (lgz_diag_one n p eta Hp Hnp)).
Defined.

(* ====================================================================== *)
(* Part 6: weak strict upper bound + the concrete converse (rLPO gives    *)
(* the wall)                                                              *)
(* ====================================================================== *)

Lemma lgz_zle_weak_lt :
  forall (n : nat) (p r : nat -> Real) (eta : Real)
    (Hp : forall i : nat, real_lt real_zero (p i))
    (Hr : forall i : nat, real_lt real_zero (r i))
    (Hnp : real_eq (real_list_sum nat p (List.seq 0 n)) real_one)
    (Hnr : real_eq (real_list_sum nat r (List.seq 0 n)) real_one)
    (Heta : real_lt real_zero eta) (Hetale : real_le eta real_one)
    (eps : Real), real_lt real_zero eps ->
  real_lt (real_interp_Z n p r eta Hp Hr) (real_plus real_one eps).
Proof.
  intros n p r eta Hp Hr Hnp Hnr Heta Hetale eps Heps.
  assert (Hstep : real_lt (real_plus real_one (real_mult eps lgz_half))
                          (real_plus real_one eps))
    by (apply (lgz_one_half_lt_one eps Heps)).
  destruct (real_interp_Z_le_one_eps n p r eta Hp Hr Hnp Hnr Heta Hetale
              (real_mult eps lgz_half)
              (real_mult_positive eps lgz_half Heps
                 (real_inv_pos_pos (real_plus real_one real_one)
                    (real_plus_positive real_one real_one
                       real_lt_zero_one real_lt_zero_one)))) as [Hlt | Heq].
  - exact (real_lt_trans (real_interp_Z n p r eta Hp Hr)
             (real_plus real_one (real_mult eps lgz_half))
             (real_plus real_one eps) Hlt Hstep).
  - exact (lgz_le_lt_trans (real_interp_Z n p r eta Hp Hr)
             (real_plus real_one (real_mult eps lgz_half))
             (real_plus real_one eps) (RealSetoid.real_eq_le _ _ Heq) Hstep).
Defined.

(* concrete converse: restricted LPO implies the LogZ wall (the exact      *)
(* Z <= 1 decision shape)                                                 *)
Theorem lgz_lpo_zle : rLPO -> lgz_LogZWall.
Proof.
  intros Hdec n p r eta Hp Hr Hnp Hnr Heta Hetale.
  assert (Hhalfpos : real_lt real_zero lgz_half)
    by exact (real_inv_pos_pos (real_plus real_one real_one)
                (real_plus_positive real_one real_one
                   real_lt_zero_one real_lt_zero_one)).
  destruct (lgz_half_eventual_ub) as [Nv HNv].
  destruct (Hdec (real_plus real_one
                    (real_opp (real_interp_Z n p r eta Hp Hr))))
    as [[c [Hc [N HN]]] | Hz].
  - (* |1 - Z| >= c implies Z < 1 (the >= 1 branch eliminated at the Q layer) *)
    apply inl.
    assert (Hcpos : Qlt 0 c) by (apply QltT_to_Qlt; exact Hc).
    assert (Hcp : real_lt real_zero (real_const c)).
    { unfold real_lt.
      exists (c * (1#2)). split.
      - apply Qlt_to_QltT.
        assert (H0 : 0 * (1#2) < c * (1#2))
          by (apply (Qmult_lt_compat_r 0 c (1#2));
              [exact (QltT_to_Qlt _ _ lgz_q_pos_half) | exact Hcpos]).
        rewrite Qmult_0_l in H0.
        exact H0.
      - exists O. intros n0 _. apply Qlt_to_QltT.
        assert (Hcz : projT1 (real_const c) n0 == c) by reflexivity.
        rewrite Hcz.
        assert (Hz0 : projT1 real_zero n0 == 0) by reflexivity.
        rewrite Hz0.
        lra. }
    destruct (lgz_zle_weak_lt n p r eta Hp Hr Hnp Hnr Heta Hetale
                (real_mult (real_const c) lgz_half)
                (real_mult_positive (real_const c) lgz_half Hcp Hhalfpos))
      as [eps2 [Heps2 [N2 HN2]]].
    exists c. split.
    + exact Hc.
    + exists (Nat.max N (Nat.max N2 Nv)). intros m Hm.
      assert (HmN : NatLe N m).
      { apply NatLe_lift.
        pose proof (NatLe_drop _ _ Hm) as Hdn.
        lia. }
      assert (HmN2 : NatLe N2 m).
      { apply NatLe_lift.
        pose proof (NatLe_drop _ _ Hm) as Hdn.
        lia. }
      assert (HmNv : NatLe Nv m).
      { apply NatLe_lift.
        pose proof (NatLe_drop _ _ Hm) as Hdn.
        lia. }
      assert (Hone : projT1 real_one m == 1) by reflexivity.
      assert (Hcz : projT1 (real_const c) m == c) by reflexivity.
      set (Zm := projT1 (real_interp_Z n p r eta Hp Hr) m) in *.
      assert (Habs1 : QltT c (Qabs (1 - Zm))).
      { pose proof (HN m HmN) as HNn.
        apply (lgz_qlt_shift_r c
                 (projT1 (real_plus real_one
                            (real_opp (real_interp_Z n p r eta Hp Hr))) m)
                 (1 - Zm)).
        - apply qeq_imp_qeqT.
          unfold Zm.
          rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one
                                               (real_opp (real_interp_Z n p r eta Hp Hr)) m)).
          rewrite (qeqT_imp_qeq _ _ (real_opp_proj (real_interp_Z n p r eta Hp Hr) m)).
          lra.
        - exact HNn. }
      pose proof (HN2 m HmN2) as H2r.
      pose proof (HNv m HmNv) as H58.
      assert (H2r' : QltT eps2 (1 + c * projT1 lgz_half m - Zm)).
      { apply (lgz_qlt_shift2_r eps2
                 (projT1 (real_plus real_one
                            (real_mult (real_const c) lgz_half)) m -
                  projT1 (real_interp_Z n p r eta Hp Hr) m)
                 (1 + c * projT1 lgz_half m - Zm)).
        - apply qeq_imp_qeqT.
          unfold Zm.
          rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one
                                               (real_mult (real_const c) lgz_half) m)).
          rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_const c) lgz_half m)).
          rewrite Hcz.
          rewrite Hone.
          lra.
        - exact H2r. }
      assert (Hchc : Qlt (c * projT1 lgz_half m) c).
      { assert (H1 : Qlt (projT1 lgz_half m * c) ((5#8) * c))
          by (apply (Qmult_lt_compat_r (projT1 lgz_half m) (5#8) c);
              [exact Hcpos | exact (QltT_to_Qlt _ _ H58)]).
        assert (H2 : Qlt ((5#8) * c) (1 * c))
          by (apply (Qmult_lt_compat_r (5#8) 1 c);
              [exact Hcpos | apply (proj2 (Qlt_alt (5#8) 1)); reflexivity]).
        assert (H3 : 1 * c == c) by ring.
        rewrite H3 in H2.
        assert (Hr4 : projT1 lgz_half m * c == c * projT1 lgz_half m) by ring.
        rewrite Hr4 in H1.
        exact (Qlt_trans _ _ _ H1 H2). }
      assert (Hs1 : Qlt Zm (1 + c * projT1 lgz_half m)).
      { pose proof (QltT_to_Qlt eps2 (1 + c * projT1 lgz_half m - Zm) H2r') as H2r'p.
        assert (Hpos2 : Qlt 0 eps2) by (apply QltT_to_Qlt; exact Heps2).
        lra. }
      assert (Hs3 : Qlt Zm (1 + c)).
      { apply (Qlt_trans Zm (1 + c * projT1 lgz_half m) (1 + c)).
        - exact Hs1.
        - lra. }
      destruct (Qlt_le_dec Zm 1) as [Hlt1 | Hge1].
      { (* Z_m < 1: c < 1 - Z_m directly *)
        apply (lgz_qlt_shift2_r c (1 - Zm) (projT1 real_one m - Zm)).
        - apply qeq_imp_qeqT.
          rewrite Hone.
          ring.
        - apply (lgz_qlt_shift2_r c (Qabs (1 - Zm)) (1 - Zm)).
          + apply qeq_imp_qeqT.
            apply Qabs_pos.
            lra.
          + exact Habs1. }
      { (* Z_m >= 1: contradicts the gap premise, eliminated *)
        exfalso.
        assert (Hle : Qle (1 - Zm) 0) by lra.
        assert (Habsp : QeqT (Qabs (1 - Zm)) (- (1 - Zm))).
        { apply (q_abs_neg_eq (1 - Zm)). exact Hle. }
        assert (HN2c : QltT c (- (1 - Zm))).
        { apply (lgz_qlt_shift2_r c (Qabs (1 - Zm)) (- (1 - Zm)));
          [ exact Habsp | exact Habs1 ]. }
        assert (HN2c2 : QltT c (Zm - 1)).
        { apply (lgz_qlt_shift2_r c (- (1 - Zm)) (Zm - 1)).
          - apply qeq_imp_qeqT.
            ring.
          - exact HN2c. }
        pose proof (QltT_to_Qlt c (Zm - 1) HN2c2) as HN2c2'.
        apply (Qlt_irrefl c).
        apply (Qlt_le_trans c (Zm - 1) c).
        { exact HN2c2'. }
        { lra. } }
  - (* 1 - Z pointwise vanishing implies Z == 1 (right arm) *)
    apply inr.
    intros del Hdel.
    destruct (Hz del Hdel) as [N HN].
    exists N. intros m Hm.
    assert (Hone : projT1 real_one m == 1) by reflexivity.
    assert (Hchain : QltT (Qabs (projT1 real_one m - projT1 (real_interp_Z n p r eta Hp Hr) m)) del).
    { pose proof (HN m Hm) as HNn.
      apply (lgz_qlt_abs_shift
               (projT1 (real_plus real_one
                          (real_opp (real_interp_Z n p r eta Hp Hr))) m)
               (projT1 real_one m - projT1 (real_interp_Z n p r eta Hp Hr) m) del).
      - apply qeq_imp_qeqT.
        rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one
                                             (real_opp (real_interp_Z n p r eta Hp Hr)) m)).
        rewrite (qeqT_imp_qeq _ _ (real_opp_proj (real_interp_Z n p r eta Hp Hr) m)).
        rewrite Hone.
        ring.
      - exact HNn. }
    assert (HnegEq : QeqT (projT1 real_one m - projT1 (real_interp_Z n p r eta Hp Hr) m)
                           (- (projT1 (real_interp_Z n p r eta Hp Hr) m - projT1 real_one m))).
    { apply qeq_imp_qeqT.
      ring. }
    apply Qlt_to_QltT.
    rewrite <- (Qabs_opp (projT1 (real_interp_Z n p r eta Hp Hr) m - projT1 real_one m)).
    exact (QltT_to_Qlt _ _
             (lgz_qlt_abs_shift (projT1 real_one m - projT1 (real_interp_Z n p r eta Hp Hr) m)
                (- (projT1 (real_interp_Z n p r eta Hp Hr) m - projT1 real_one m)) del
                HnegEq Hchain)).
Defined.

(* ====================================================================== *)
(* Part 7: the decision piece - the joint account (generic forward and    *)
(* concrete converse)                                                     *)
(* ====================================================================== *)

Definition lgz_equivalence :
  And (forall (ZWf : Real -> Real),
         (forall x : Real,
             sigT (fun xi : Real =>
               real_eq (ZWf xi)
                 (real_plus real_one (real_opp (real_mult x x))))) ->
         (forall x : Real, real_le (ZWf x) real_one) -> rLPO)
      (rLPO -> lgz_LogZWall) :=
  (lgz_log_z_wall_lpo, lgz_lpo_zle).

(* ====================================================================== *)
(* Section 5: the log-2 carrier piece                                     *)
(* ====================================================================== *)

(* the log 2 carrier: -log(1/2) = -(1 * (-ln 2)), the sign flip of the      *)
(* binary-point 1/2 axis                                                   *)
Definition ltb_log_two : Real := real_opp (dyd_axis_neg 0).

(* compatibility: pointwise identity with the existing inline constant      *)
(* face (dyd_ln2), so the negated flip loads both faces consistently       *)
Theorem ltb_log_two_eq_ln2 : real_eq ltb_log_two dyd_ln2.
Proof.
  apply real_eq_of_zero_diff. intro n. apply qeq_imp_qeqT.
  unfold ltb_log_two, dyd_axis_neg.
  rewrite (qeqT_imp_qeq _ _ (real_opp_proj (real_mult (real_const (Z.of_nat (Nat.succ 0) # 1)) (real_opp dyd_ln2)) n)).
  rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_const (Z.of_nat (Nat.succ 0) # 1)) (real_opp dyd_ln2) n)).
  rewrite (qeqT_imp_qeq _ _ (real_const_proj (Z.of_nat (Nat.succ 0) # 1) n)).
  rewrite (qeqT_imp_qeq _ _ (real_opp_proj dyd_ln2 n)).
  assert (Hz1 : (Z.of_nat (Nat.succ 0) # 1) == (1#1)%Q) by reflexivity.
  rewrite Hz1.
  ring.
Defined.

(* the log 2 closed-form two-sided envelope (the negated flip of the       *)
(* ln(1/2) envelope; width 2 * t2 n)                                      *)
Theorem ltb_log_two_env : forall n : nat,
  sigT (fun lo : Q => sigT (fun hi : Q =>
    And (real_le_b (real_const lo) ltb_log_two)
        (And (real_le_b ltb_log_two (real_const hi))
             (QeqT (hi - lo) (2 * t2 n))))).
Proof.
  intro n.
  destruct (dyd_ln_env_neg 0 n) as [lo0 [hi0 [Hlo [Hhi Hw]]]].
  exists ((- hi0)%Q). exists ((- lo0)%Q).
  unfold ltb_log_two.
  split.
  - (* lower end -hi0: the flip of Hhi plus const sign normalization *)
    apply (dyd_le_b_eq_l _ _ _
             (dyd_le_b_opp_flip _ _ Hhi)
             (dyd_opp_const_eq hi0)).
  - split.
    + (* upper end -lo0: the flip of Hlo plus const sign normalization *)
      apply (dyd_le_b_eq_r _ _ _
               (dyd_le_b_opp_flip _ _ Hlo)
               (dyd_opp_const_eq lo0)).
    + (* width: (-lo0) - (-hi0) = hi0 - lo0 = 2 * (1 * t2 n) = 2 * t2 n *)
      apply qeq_imp_qeqT. apply qeqT_imp_qeq in Hw.
      setoid_replace ((- lo0) - (- hi0))%Q with (hi0 - lo0)%Q by ring.
      rewrite Hw.
      assert (Hz1 : (Z.of_nat (Nat.succ 0) # 1) == (1#1)%Q) by reflexivity.
      rewrite Hz1. ring.
Defined.

(* Q-layer rate: the envelope width 2 * t2 n = 1/(n+1) converges           *)
(* constructively (the constant instance of the ln-2 envelope rate)        *)
Theorem ltb_log_two_rate : forall eps : Q, QltT 0 eps ->
  sigT (fun N : nat => forall n : nat, NatLe N n ->
    QltT (2 * t2 n) eps).
Proof.
  intros eps Heps.
  destruct (c3e_env_rate_ln2 eps (QltT_to_Qlt _ _ Heps)) as [N HN].
  exists N. intros n Hn.
  apply HN.
  exact (NatLe_drop N n Hn).
Defined.

(* machine face: real_log 2 (with the dyd_const_pos positivity witness)    *)
(* pinned in the closed envelope [1/2, 1]. The lower face is the           *)
(* 1 - 1/m shape (endpoints normalized through the real_inv_pos constant   *)
(* projection); the upper face is the m - 1 shape.                        *)
Lemma ltb_two_Qpos : QltT 0 (2#1)%Q.
Proof.
  apply Qlt_to_QltT.
  unfold Qlt.
  cbn [Qnum Qden].
  lia.
Defined.

Theorem ltb_log_two_machine_bounds :
  sigT (fun lo : Q => sigT (fun hi : Q =>
    And (real_le_b (real_const lo)
                    (real_log (real_const (2#1)%Q)
                              (dyd_const_pos (2#1)%Q ltb_two_Qpos)))
        (And (real_le_b (real_log (real_const (2#1)%Q)
                                   (dyd_const_pos (2#1)%Q ltb_two_Qpos))
                        (real_const hi))
             (QeqT (hi - lo) ((1#1)%Q - (1#2)%Q))))).
Proof.
  assert (Hnorm_lo :
    real_eq (real_plus real_one
               (real_opp (real_inv_pos (real_const (2#1)%Q)
                          (dyd_const_pos (2#1)%Q ltb_two_Qpos))))
            (real_const (1#2)%Q)).
  { apply real_eq_of_zero_diff. intro n. apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one
                                               (real_opp (real_inv_pos (real_const (2#1)%Q)
                                                          (dyd_const_pos (2#1)%Q ltb_two_Qpos))) n)).
    rewrite (qeqT_imp_qeq _ _ (real_opp_proj (real_inv_pos (real_const (2#1)%Q)
                                               (dyd_const_pos (2#1)%Q ltb_two_Qpos)) n)).
    rewrite (qeqT_imp_qeq _ _ (dyd_const_inv_proj (2#1)%Q ltb_two_Qpos n)).
    rewrite (qeqT_imp_qeq _ _ (real_const_proj (1#2)%Q n)).
    assert (Hone : projT1 real_one n == 1) by reflexivity.
    rewrite Hone.
    assert (Hhalf : (1 / (2#1)%Q) == (1#2)%Q) by reflexivity.
    rewrite Hhalf.
    ring. }
  assert (Hnorm_hi :
    real_eq (real_plus (real_const (2#1)%Q) (real_opp real_one))
            (real_const (1#1)%Q)).
  { apply real_eq_of_zero_diff. intro n. apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (real_plus_proj (real_const (2#1)%Q) (real_opp real_one) n)).
    rewrite (qeqT_imp_qeq _ _ (real_opp_proj real_one n)).
    rewrite (qeqT_imp_qeq _ _ (real_const_proj (2#1)%Q n)).
    rewrite (qeqT_imp_qeq _ _ (real_const_proj (1#1)%Q n)).
    assert (Hone : projT1 real_one n == 1) by reflexivity.
    rewrite Hone.
    ring. }
  exists ((1#2)%Q). exists ((1#1)%Q). split.
  - (* lower: 1 - 1/2 = 1/2 *)
    apply (dyd_le_b_eq_l _ _ _
             (evd_log_ge_inv_one_B (real_const (2#1)%Q)
                (dyd_const_pos (2#1)%Q ltb_two_Qpos))
             Hnorm_lo).
  - split.
    + (* upper: 2 - 1 = 1 *)
      apply (dyd_le_b_eq_r _ _ _
               (real_log_le_linear_B (real_const (2#1)%Q)
                  (dyd_const_pos (2#1)%Q ltb_two_Qpos))
               Hnorm_hi).
    + (* width: 1 - 1/2 self-evident *)
      apply qeq_imp_qeqT. apply Qeq_refl.
Defined.

(* ====================================================================== *)
(* Tail assumption audit: one Print Assumptions per piece theorem         *)
(* ====================================================================== *)

Print Assumptions logc2_plus_swap_mid.
Print Assumptions logc2_plus_exchange.
Print Assumptions logc2_logpair_zero.
Print Assumptions logc2_opp_h_temp.
Print Assumptions logc2_kl21_temp_swap.
Print Assumptions logc2_kl12_temp_swap.
Print Assumptions logc_temp_strict_ident2.
Print Assumptions lrdf_req_minus_unfold.
Print Assumptions lrdf_inv_le_of_one_le_mul.
Print Assumptions lrdf_mult_opp_r.
Print Assumptions lrdf_cancel_r.
Print Assumptions lrdf_cancel_l_opp.
Print Assumptions lrdf_t_abs_eq.
Print Assumptions lrdf_t_lt_of.
Print Assumptions lrdf_opp_split_eq.
Print Assumptions lrdf_xh_eq.
Print Assumptions lrdf_plus_minus.
Print Assumptions lrdf_s_plus_eq.
Print Assumptions lrdf_mul_inv_one.
Print Assumptions lrdf_mul_h_inv.
Print Assumptions lrdf_inner_one_opp_inv.
Print Assumptions lrdf_t_plus_inv_minus_one.
Print Assumptions lrdf_half_le_one_t.
Print Assumptions lrdf_core_abs_bound.
Print Assumptions lrdf_log_root.
Print Assumptions lrdf_rdf_log_diff.
Print Assumptions l2e_gap1.
Print Assumptions l2e_gap2.
Print Assumptions l2e_den_pos.
Print Assumptions l2e_mag_inv.
Print Assumptions l2e_mag_pos.
Print Assumptions l2e_mag_nonneg.
Print Assumptions l2e_mag_lt.
Print Assumptions l2e_pair_diff_pos.
Print Assumptions l2e_mag_antitone.
Print Assumptions l2e_mag_decr.
Print Assumptions l2e_mag_decr_pos_step.
Print Assumptions l2e_term_abs.
Print Assumptions l2e_pair_factor.
Print Assumptions l2e_pair_abs.
Print Assumptions l2e_boundary.
Print Assumptions l2e_boundary_rev.
Print Assumptions l2e_even_pair_factor.
Print Assumptions l2e_even_step.
Print Assumptions l2e_odd_step.
Print Assumptions l2e_even_mono.
Print Assumptions l2e_odd_mono.
Print Assumptions l2e_even_le_odd.
Print Assumptions l2e_parity_gap.
Print Assumptions l2e_tail_bound.
Print Assumptions l2e_alt_two_sided.
Print Assumptions l2e_modulus_bound.
Print Assumptions l2e_cauchy_modulus.
Print Assumptions lgz_q_pos_half.
Print Assumptions lgz_q_pos_quarter.
Print Assumptions lgz_q_pos_quarterT.
Print Assumptions lgz_q_abs_lt_bounds_ub.
Print Assumptions lgz_q_abs_lt_bounds_lb.
Print Assumptions lgz_qltT_eq_compat_r.
Print Assumptions lgz_qlt_shift.
Print Assumptions lgz_qlt_shift2_r.
Print Assumptions lgz_qlt_abs_shift.
Print Assumptions lgz_qlt_shift_r.
Print Assumptions lgz_q_decode_lt.
Print Assumptions lgz_q_decode_eq.
Print Assumptions lgz_le_lt_trans.
Print Assumptions lgz_half_eq.
Print Assumptions lgz_half_lt_one.
Print Assumptions lgz_half_eventual_ub.
Print Assumptions lgz_half_lt_eps.
Print Assumptions lgz_one_half_lt_one.
Print Assumptions lgmech_wall_zle.
Print Assumptions lgz_log_z_wall_lpo.
Print Assumptions lgz_pow_split.
Print Assumptions lgz_diag_one.
Print Assumptions lgz_diag_no_gap.
Print Assumptions lgz_zle_weak_lt.
Print Assumptions lgz_lpo_zle.
Print Assumptions ltb_log_two_eq_ln2.
Print Assumptions ltb_log_two_env.
Print Assumptions ltb_log_two_rate.
Print Assumptions ltb_two_Qpos.
Print Assumptions ltb_log_two_machine_bounds.
