(* ========================================================================== *)
(* Module   : abl_MixLogAB_htv_free_02                                        *)
(* Mission. Eliminates the Htv premise slot from the two selector theorems   *)
(*   mixa_k_select_log (UpReqMixLogA) and mixb_k_select_log (UpReqMixLogB):   *)
(*   for kappa with 0 < kappa < 1, TV0 with real_zero <= TV0, and budget      *)
(*   with real_zero < budget, there exists k : nat such that                  *)
(*   real_mult (tv_rpow kappa k) TV0 < budget holds in Set. The Q upper       *)
(*   bound certificate Htv : sigT (fun v : Q => real_le TV0 (real_const v))   *)
(*   is not required: the witness is manufactured internally from            *)
(*   real_arch TV0, so each conclusion keeps the original statement face      *)
(*   while its premise list shrinks by one slot (a strictly larger domain).   *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp,                  *)
(*   S04_RealExpLogConv, S05_AlignmentGRPO, S06_DiffSamplingGibbs,            *)
(*   S07_RealSetoidExpLog, S08_RealMainlineDPO, S09_EntropyReal,              *)
(*   S10_KVQuantTrig, S11_TP3B5, S12_B5RecycleSF, S13_NLiveAudit,             *)
(*   S14_B5BatchBlock, S15_TailFEPUp, UpTVDoeblin, UpReqIterGeomRate,         *)
(*   KLWallClosed, UpReqMixLogA, UpReqMixLogB; Stdlib QArith.Qring,           *)
(*   QArith.Qabs, ZArith, Lia, Lqa, PeanoNat, Setoid, Extraction.             *)
(* References. UpReqMixLogA.v mixa_k_select_log, mixa_pow_budget_log and      *)
(*   mixa_pow_budget_log_cert; UpReqMixLogB.v mixb_k_select_log with its      *)
(*   kappa0 extraction bridge and Q window machinery.                         *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" abl_MixLogAB_htv_free_02.v *)
(* ========================================================================== *)
From Stdlib Require Import QArith.Qring.
From Stdlib Require Import QArith.Qabs.
From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From Stdlib Require Import Lqa.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Setoid.
From Stdlib Require Import Extraction.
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
Require Import UpTVDoeblin.
Require Import UpReqIterGeomRate.
Require Import KLWallClosed.
Require Import UpReqMixLogA.
Require Import UpReqMixLogB.

(* ========================================================================== *)
(* Section 1. A part: Htv-free restatement of mixa_k_select_log, with the    *)
(*   bound certificate supplied internally (split restatement).              *)
(* ========================================================================== *)
(* Prop-level selection wrapper: mixa_sel_accounts pairs its two selection   *)
(*   accounts with the Set-level product type, and extraction rejects that   *)
(*   shape, so this wrapper restates the same two accounts under the logical *)
(*   conjunction connective and stays Qed-opaque; the extraction walk then   *)
(*   treats it as a pure erasure bridge and never enters the original.       *)
Lemma abl_mixa_sel_accounts_and :
  forall (kappa0 v b0 : Q),
    QltT (0 # 1)%Q kappa0 ->
    QltT kappa0 (1 # 1)%Q ->
    QltT (0 # 1)%Q v ->
    QltT (0 # 1)%Q b0 ->
    (mixa_test kappa0 v b0 (mixa_k_log_of kappa0 v b0) = true /\
     forall (j : nat),
       NatLe (Datatypes.S j) (mixa_k_log_of kappa0 v b0) ->
       mixa_test kappa0 v b0 j = false).
Proof.
  intros kappa0 v b0 Hpos Hlt1 Hvpos Hb0pos.
  destruct (mixa_sel_accounts kappa0 v b0 Hpos Hlt1 Hvpos Hb0pos)
    as [Htest Hmin].
  split.
  - exact Htest.
  - exact Hmin.
Qed.
Theorem abl_mixa_k_select_log_htv_free : forall (kappa TV0 budget : Real),
  real_lt real_zero kappa -> real_lt kappa real_one ->
  real_le real_zero TV0 ->
  real_lt real_zero budget ->
  sigT (fun k : nat => real_lt (real_mult (tv_rpow kappa k) TV0) budget).
Proof.
  intros kappa TV0 budget Hk1 Hk2 Ha Hb. unfold real_le in Ha.
  destruct Ha as [Halt | Haq].
  - (* TV0 > 0 branch: the original proof consumed Htv here; this restatement
       supplies the upper bound certificate internally via real_arch TV0 and
       then follows the mixa_pow_budget_log_cert assembly channel step by
       step, taking the selection accounts through the conjunction wrapper
       above so that extraction meets no Set inductive at a Prop instance. *)
    destruct (real_arch TV0) as [Nv [Hge Hv]].
    pose (v := (Qmake (Z.of_nat Nv) 1)%Q).
    assert (Hvle : real_le TV0 (real_const v)) by exact (inl Hv).
    destruct Hk2 as [epsk [Hposk [Nk HNk]]].
    destruct Hb as [epsb [Hposb [Nb HNb]]].
    destruct (mixa_k0_bridge kappa epsk Nk Hposk HNk)
      as [Hk0posT [Hk0lt1T Hk0real]].
    destruct (mixa_b0_bridge budget epsb Nb Hposb HNb)
      as [Hb0posT Hb0real].
    assert (HvQ : QltT (0 # 1)%Q v)
      by exact (mixa_const_lt_inv0 v real_zero
                 (real_lt_le_trans real_zero TV0 (real_const v) Halt Hvle)).
    destruct (abl_mixa_sel_accounts_and (mixa_k0 epsk) v (mixa_b0 epsb)
                Hk0posT Hk0lt1T HvQ Hb0posT) as [Htest Hmin].
    exists (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb)).
    exact (real_le_lt_trans
            (real_mult
               (tv_rpow kappa (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb)))
               TV0)
            (real_mult
               (tv_rpow (real_const (mixa_k0 epsk))
                  (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb)))
               (real_const v))
            budget
            (mixa_prod_le
               (tv_rpow kappa (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb)))
               (tv_rpow (real_const (mixa_k0 epsk))
                  (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb)))
               TV0 (real_const v)
               (mixa_rpow_le kappa (real_const (mixa_k0 epsk))
                  (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb)) Hk1
                  (inl Hk0real)
                  (inl (real_const_pos (mixa_k0 epsk) Hk0posT)))
               Hvle
               (inl Halt)
               (mixa_rpow_nonneg (real_const (mixa_k0 epsk))
                  (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb))
                  (inl (real_const_pos (mixa_k0 epsk) Hk0posT))))
            (real_eq_lt_lt
               (real_mult
                  (tv_rpow (real_const (mixa_k0 epsk))
                     (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb)))
                  (real_const v))
               (real_const
                  (Qmult (igr_qpow (mixa_k0 epsk)
                            (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb)))
                     v))
               budget
               (real_eq_trans
                  (real_mult
                     (tv_rpow (real_const (mixa_k0 epsk))
                        (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb)))
                     (real_const v))
                  (real_mult
                     (real_const
                        (igr_qpow (mixa_k0 epsk)
                           (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb))))
                     (real_const v))
                  (real_const
                     (Qmult (igr_qpow (mixa_k0 epsk)
                               (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb)))
                        v))
                  (RealSetoid.real_eq_mult_compat
                     (tv_rpow (real_const (mixa_k0 epsk))
                        (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb)))
                     (real_const v)
                     (real_const
                        (igr_qpow (mixa_k0 epsk)
                           (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb))))
                     (real_const v)
                     (mixa_rpow_const (mixa_k0 epsk)
                        (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb)))
                     (real_eq_refl (real_const v)))
                  (mixa_const_mult
                     (igr_qpow (mixa_k0 epsk)
                        (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb))) v))
               (real_lt_trans
                  (real_const
                     (Qmult (igr_qpow (mixa_k0 epsk)
                               (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb)))
                        v))
                  (real_const (mixa_b0 epsb))
                  budget
                  (real_const_lt
                     (Qmult (igr_qpow (mixa_k0 epsk)
                               (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb)))
                        v)
                     (mixa_b0 epsb)
                     (mixa_test_qlt (mixa_k0 epsk) v (mixa_b0 epsb)
                        (mixa_k_log_of (mixa_k0 epsk) v (mixa_b0 epsb)) Htest))
                  Hb0real))).
  - (* TV0 = 0 branch: the original Htv is not consumed here; the k := 0
       computation chain is transcribed verbatim. *)
    exists 0%nat.
    apply (real_eq_lt_lt (real_mult (tv_rpow kappa 0) TV0) real_zero budget).
    + apply (real_eq_trans (real_mult (tv_rpow kappa 0) TV0)
               (real_mult real_one TV0) real_zero).
      * exact (RealSetoid.real_eq_mult_compat (tv_rpow kappa 0) TV0
                   real_one TV0
                   (real_eq_refl real_one) (real_eq_refl TV0)).
      * apply (real_eq_trans (real_mult real_one TV0) TV0 real_zero).
        -- exact (mixa_mult_one_l TV0).
        -- exact (real_eq_sym _ _ Haq).
    + exact Hb.
Defined.

(* ========================================================================== *)
(* Section 2. B part: Htv-free restatement of mixb_k_select_log, with the    *)
(*   certificate internalized and the whole downstream chain preserved.      *)
(* ========================================================================== *)
Definition abl_mixb_k_select_log_htv_free (kappa TV0 budget : Real)
  (Hk1 : real_lt real_zero kappa) (Hk2 : real_lt kappa real_one)
  (Ha : real_le real_zero TV0) (Hb : real_lt real_zero budget)
  : sigT (fun k : nat => real_lt (real_mult (tv_rpow kappa k) TV0) budget).
Proof.
  destruct Hk2 as [epsK [HepsK [NK HNK]]].
  destruct Hb as [epsB [HepsB [NB HNB]]].
  (* Htv slot resolved by internalizing the certificate: the upper bound
     witness comes from real_arch TV0, replacing the original destruct Htv;
     the kappa0 extraction bridge below is preserved verbatim. *)
  destruct (real_arch TV0) as [Nv [HgeN Hvarch]].
  assert (Htv : sigT (fun v : Q => real_le TV0 (real_const v))).
  { exists (Qmake (Z.of_nat Nv) 1). exact (inl Hvarch). }
  destruct Htv as [v Hvc].
  assert (Hk0 : 0 < 1 - mixb_mu epsK)
    by (apply mixb_kappa0_pos; exact (QltT_to_Qlt 0 epsK HepsK)).
  assert (Hk0lt : 1 - mixb_mu epsK < 1)
    by (apply mixb_kappa0_lt_one; exact (QltT_to_Qlt 0 epsK HepsK)).
  assert (Hb0 : 0 < epsB * (1 # 2)).
  { apply (Qmult_lt_0_compat epsB (1 # 2)).
    - exact (QltT_to_Qlt 0 epsB HepsB).
    - exact mixb_q_12_pos. }
  assert (Hk0le : real_le kappa (real_const (1 - mixb_mu epsK))).
  { apply (RealSetoid.real_lt_le_iff_req). left.
    exact (mixb_kappa0_bridge kappa epsK NK HepsK HNK). }
  assert (Hc0pos : real_lt real_zero (real_const (1 - mixb_mu epsK)))
    by exact (mixb_qpos_const_lt _ Hk0).
  assert (Hbb : real_lt (real_const (epsB * (1 # 2))) budget)
    by exact (mixb_b0_bridge budget epsB NB HepsB HNB).
  assert (Hv0 : 0 <= v) by exact (mixb_v_nonneg TV0 v Ha Hvc).
  destruct (mixb_qtest (1 - mixb_mu epsK) v (epsB * (1 # 2)) 0%nat) eqn:Hq0.
  - (* k := 0: the bound TV0' <= b0 already holds. *)
    exists 0%nat.
    exact (mixb_real_chain kappa TV0 budget (1 - mixb_mu epsK) v (epsB * (1 # 2)) 0%nat
             Hk1 Hk0le Hc0pos Ha Hvc Hbb Hq0).
  - (* Doubling and bisection: real_arch gives the fallback window and the
       Q-level engine pins the exact point. *)
    pose (k0 := (1 - mixb_mu epsK)%Q).
    pose (wb := ((1 - k0) * (epsB * (1 # 2)))%Q).
    assert (Hwbpos : 0 < wb).
    { pose proof (mixb_mu_pos epsK (QltT_to_Qlt 0 epsK HepsK)) as Hmu.
      unfold wb, k0.
      apply (Qmult_lt_0_compat (1 - (1 - mixb_mu epsK)) (epsB * (1 # 2)));
        [lra | exact Hb0]. }
    assert (Hwbne : ~ (wb == 0)).
    { intro He. apply (Qlt_not_eq 0 wb Hwbpos). apply mixb_qeq_sym. exact He. }
    destruct (real_arch (real_const (v * Qinv wb))) as [nA Hpair].
    destruct Hpair as [Hnge2 Harchlt].
    assert (Hnge2p : (2 <= nA)%nat) by exact (NatLe_drop_le _ _ Hnge2).
    assert (Hqarch : Qlt (v * Qinv wb) (Z.of_nat nA # 1))
      by exact (mixb_const_lt_to_Qlt _ _ Harchlt).
    assert (Hwin : Qle v ((Z.of_nat nA # 1) * wb)).
    { pose proof (Qmult_lt_compat_r (v * Qinv wb) (Z.of_nat nA # 1) wb Hwbpos
                    Hqarch) as Hmul.
      rewrite (mixb_qmul_inv_cancel v wb Hwbpos) in Hmul.
      exact (Qlt_le_weak v ((Z.of_nat nA # 1) * wb) Hmul). }
    assert (HpassnA : mixb_qtest (1 - mixb_mu epsK) v (epsB * (1 # 2)) nA = true).
    { apply (mixb_window_test_true (1 - mixb_mu epsK) v (epsB * (1 # 2)) nA
               Hk0 Hk0lt Hv0 Hb0); [lia | exact Hwin]. }
    destruct (mixb_qsel (1 - mixb_mu epsK) v (epsB * (1 # 2)) nA) as [r c] eqn:Hsel.
    destruct (mixb_qsel_account_ex (1 - mixb_mu epsK) v (epsB * (1 # 2)) nA r c
                Hk0 Hk0lt Hv0 Hnge2p
                (ex_intro _ nA (conj (Nat.le_refl nA) HpassnA)) Hq0 Hsel)
      as [Hrpass [Hrmin Hcnt]].
    exists r.
    exact (mixb_real_chain kappa TV0 budget (1 - mixb_mu epsK) v (epsB * (1 # 2)) r
             Hk1 Hk0le Hc0pos Ha Hvc Hbb Hrpass).
Defined.
(* ============================================================ *)
(* Extraction probe: Obj.magic count is 0; Print Assumptions is  *)
(* closed under the global context for both conclusions.         *)
(* ============================================================ *)

Extraction "abl_MixLogAB_htv_free_02_probe.ml"
  abl_mixa_k_select_log_htv_free abl_mixb_k_select_log_htv_free.

Print Assumptions abl_mixa_k_select_log_htv_free.
Print Assumptions abl_mixb_k_select_log_htv_free.
