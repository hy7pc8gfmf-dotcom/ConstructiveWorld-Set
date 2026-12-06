(* ========================================================================= *)
(* Module   : VajdaClose2                                                    *)
(* Mission. Independent closure of the two residual obligations recorded in  *)
(*   UpReqVajdaBound: (1) vjc_kl_term_self, the endpoint sharpness identity  *)
(*   real_kl_term p p == 0 for every positive p, closed from real_inv_pos    *)
(*   correctness through the RealSetoid compatibility family and            *)
(*   pnt_ring_eq; (2) the saturation branch chain c3e_ln2_real <=_B KL2 on   *)
(*   289/400 <= TV^2, assembled from vb_ln2_upper_env, the Set-face numeric  *)
(*   cap certificate vjc_l2hi9_cap_T (vb_l2hi9 <= 18/25 at n = 9, decided    *)
(*   by Qle_bool on cross products 836623175 <= 838053216) and vb_vajda_sat. *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp,                 *)
(*   S04_RealExpLogConv, S05_AlignmentGRPO, S06_DiffSamplingGibbs,           *)
(*   S07_RealSetoidExpLog, S08_RealMainlineDPO, S09_EntropyReal,             *)
(*   S10_KVQuantTrig, S11_TP3B5, S12_B5RecycleSF, S13_NLiveAudit,            *)
(*   S14_B5BatchBlock, S15_TailFEPUp, UpRealLeB, UpReqTVAbsEps,              *)
(*   UpReqPinskerTransport, UpReqConstEnvelope, PinskerTwoPoint,             *)
(*   UpReqVajdaBound (all read-only); Stdlib List, QArith, Lqa, Lia, Arith.  *)
(* References. UpReqVajdaBound pending-goal annotations for the kl-term      *)
(*   self slot and the saturation direct form; RealSetoid compatibility      *)
(*   family; frozen cross-product table 836623175 <= 838053216.              *)
(* Constructivity. All conclusions live in Set (real_eq / real_le_b /        *)
(*   QleT'); proofs are constructive, ending Defined; zero axioms, zero      *)
(*   admits, no classical extensions.                                        *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" VajdaClose2.v *)
(* ========================================================================= *)

Set Printing Width 500.

From Stdlib Require Import List.
Import ListNotations.
From Stdlib Require Import QArith.Qring.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround.
From Stdlib Require Import Lqa Lia.
From Stdlib Require Import Arith.Arith.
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
Require Import UpReqTVAbsEps.
Require Import UpReqPinskerTransport.
Require Import UpReqConstEnvelope.
Require Import PinskerTwoPoint.
Require Import UpReqVajdaBound.

(* Section 1: kl-term self identity at equal endpoints *)

Theorem vjc_kl_term_self : forall (p : Real) (Hp : real_lt real_zero p),
  real_eq (real_kl_term p p Hp Hp) real_zero.
Proof.
  intros p Hp.
  assert (Hone : real_eq (real_mult p (real_inv_pos p Hp)) real_one)
    by exact (real_inv_pos_correct p Hp).
  assert (Hlog : real_eq (real_log (real_mult p (real_inv_pos p Hp))
                             (real_mult_positive p (real_inv_pos p Hp) Hp
                                (real_inv_pos_pos p Hp)))
                         real_zero).
  { apply (real_eq_trans _ (real_log real_one real_lt_zero_one) _).
    - apply (real_log_wd _ real_one _ real_lt_zero_one Hone).
    - exact (real_log_one real_lt_zero_one). }
  unfold real_kl_term.
  apply (real_eq_trans _ (real_mult p (real_opp real_zero)) _).
  - apply (RealSetoid.real_eq_mult_compat p
             (real_opp (real_log (real_mult p (real_inv_pos p Hp))
                                    (real_mult_positive p (real_inv_pos p Hp) Hp
                                       (real_inv_pos_pos p Hp)))) p (real_opp real_zero)).
    + apply real_eq_refl.
    + apply RealSetoid.real_eq_opp_compat. exact Hlog.
  - apply (real_eq_trans _ (real_mult p real_zero) _).
    + apply (RealSetoid.real_eq_mult_compat p (real_opp real_zero) p real_zero).
      * apply real_eq_refl.
      * exact vb_opp_zero.
    + pnt_ring_eq.
Defined.

(* Section 2: Set-face numeric cap certificate for the n = 9 envelope *)

(* vb_l2hi9 = sum9 + 1/20 stays under 18/25. Qle_bool decides on the closed *)
(* rationals (cross products 836623175 <= 838053216) and Id true is read    *)
(* off by reflexivity; UpReqVajdaBound keeps a Prop-face twin of the same   *)
(* cap, this lemma is the redundant Set-face certificate.                   *)
Lemma vjc_l2hi9_cap_T : QleT' vb_l2hi9 (18#25).
Proof. unfold QleT'. vm_compute. reflexivity. Defined.

(* Section 3: lift of the cap to the bounded order on Real constants *)

Lemma vjc_l2hi9_cap_le_b : real_le_b (real_const vb_l2hi9) (real_const (18#25)).
Proof.
  apply real_le_to_le_b.
  apply vb_const_le.
  exact vjc_l2hi9_cap_T.
Defined.

(* Section 4: saturation branch, direct form of the log2 bound *)

(* On the saturation segment 289/400 <= TV^2 the Cauchy real ln 2 is below *)
(* KL2 in the bounded order. Chain: c3e_ln2_real <= 18/25 by the single    *)
(* sided upper envelope vb_ln2_upper_env at n = 9 plus the Section 2 cap,  *)
(* then 18/25 <= KL2 by vb_vajda_sat, welded by pnt_le_b_trans.            *)
(* UpReqVajdaBound already carries the conjunction form; this statement is *)
(* its transitive closure, not a duplicate.                                *)
Theorem vjc_vajda_sat_log2_direct : forall (p q : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (H1p : real_lt real_zero (real_plus real_one (real_opp p)))
  (H1q : real_lt real_zero (real_plus real_one (real_opp q)))
  (Hne : Or (real_lt p q) (real_lt q p))
  (Hsat : real_le (real_const (289#400)) (p2_tvsq p q)),
  real_le_b c3e_ln2_real (vb_kl2 p q Hp Hq H1p H1q).
Proof.
  intros p q Hp Hq H1p H1q Hne Hsat.
  apply (pnt_le_b_trans c3e_ln2_real (real_const (18#25))
           (vb_kl2 p q Hp Hq H1p H1q)).
  - apply (pnt_le_b_trans c3e_ln2_real (real_const vb_l2hi9)
             (real_const (18#25))).
    + exact vb_ln2_upper_env.
    + exact vjc_l2hi9_cap_le_b.
  - exact (vb_vajda_sat p q Hp Hq H1p H1q Hne Hsat).
Defined.

Print Assumptions vjc_kl_term_self.
Print Assumptions vjc_vajda_sat_log2_direct.
Print Assumptions vjc_l2hi9_cap_T.
Print Assumptions vjc_l2hi9_cap_le_b.

Extraction "vjc_ex_probe.ml" vjc_kl_term_self vjc_l2hi9_cap_T
  vjc_l2hi9_cap_le_b vjc_vajda_sat_log2_direct vb_l2hi9 Qle_bool Qred.
