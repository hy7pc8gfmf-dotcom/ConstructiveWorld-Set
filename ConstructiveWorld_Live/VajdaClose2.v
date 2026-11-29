(* ========================================================================= *)
(* Module   : VajdaClose2                                                    *)
(* Mission.   Two independent closure statements for the two-point KL /      *)
(*            Vajda envelope.  (1) The self-overlap vanishing lemma          *)
(*            real_kl_term p p == 0 for 0 < p: p * inv(p) == 1 by            *)
(*            real_inv_pos_correct, then the logarithm laws give the factor  *)
(*            -log(p/p) == 0.  (2) The logarithm saturation chain            *)
(*            c3e_ln2_real <=_B vb_kl2 p q on the segment 289/400 <= TV^2,   *)
(*            welded by order transitivity through the rational cap         *)
(*            ln 2 <= envelope_9 <= 18/25 and the lower bound 18/25 <= KL2.  *)
(* Dependencies. Stdlib: List, QArith (QArith/Qabs/Qround/Qring), Arith,     *)
(*            Lqa, Lia.  Landed world: S01_BaseRing..S15_TailFEPUp (the      *)
(*            Cauchy Real carrier and its setoid), UpRealLeB (real_le_b,     *)
(*            real_le_to_le_b), UpReqTVAbsEps, UpReqPinskerTransport         *)
(*            (pnt_le_b_trans, pnt_ring_eq), UpReqConstEnvelope              *)
(*            (c3e_ln2_real), PinskerTwoPoint (p2_tvsq), UpReqVajdaBound     *)
(*            (vb_kl2, vb_l2hi9, vb_opp_zero, vb_const_le, vb_ln2_upper_env, *)
(*            vb_vajda_sat).                                                 *)
(* References. Statement shapes mirror the two declared open slots of the    *)
(*            upstream Vajda envelope module; every step consumes library    *)
(*            lemmas of fixed public signatures.                             *)
(* Constructivity. All statement faces are Set-valued (real_lt, real_eq,     *)
(*            real_le_b, QleT', Set-level Or): no Prop statement and no      *)
(*            extractable Prop component.  Prop is used only inside proof    *)
(*            bodies (QleT'_to_Qle into the Prop Qle face of vb_const_le;    *)
(*            boolean reflection of rational order computations).  The four  *)
(*            items are Qed-sealed proof terms only; no Definition is        *)
(*            introduced, so nothing blocks transparency or extraction.      *)
(* Build. coqc -native-compiler no -q -Q <Set Live root> "" VajdaClose2.v    *)
(* ========================================================================= *)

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

(* ========================================================================= *)
(* Section 1: self-overlap vanishing of the KL term.                         *)
(*   For 0 < p, real_kl_term p p = p * (-log(p/p)); p * inv(p) == 1 forces   *)
(*   log(p/p) == log(1) == 0, and the mult/opp compatibilities close.        *)
(* ========================================================================= *)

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
Qed.

(* ========================================================================= *)
(* Section 2: rational cap certificate on the ln-2 envelope.                 *)
(*   vb_l2hi9 = sum_9 + 1/20 <= 18/25; the cross-multiplied integer test     *)
(*   836623175 <= 838053216 is discharged by boolean reflection of the       *)
(*   closed rational terms (QleT' = Id (Qle_bool _ _) true).                 *)
(* ========================================================================= *)

Lemma vjc_l2hi9_cap_T : QleT' vb_l2hi9 (18#25).
Proof. unfold QleT'. vm_compute. reflexivity. Qed.

(* ========================================================================= *)
(* Section 3: lift of the cap to the Bishop order on constants.              *)
(*   QleT' -> Qle through the two-way rational bridge, then vb_const_le      *)
(*   embeds it as real_le between real_const values; the exported face is    *)
(*   the Set-valued real_le_b.                                               *)
(* ========================================================================= *)

Lemma vjc_l2hi9_cap_le_b : real_le_b (real_const vb_l2hi9) (real_const (18#25)).
Proof.
  apply real_le_to_le_b.
  apply vb_const_le.
  exact vjc_l2hi9_cap_T.
Qed.

(* ========================================================================= *)
(* Section 4: the logarithm saturation chain.                                *)
(*   On the saturation segment (289/400 <= TV^2), ln 2 (the Cauchy real      *)
(*   c3e_ln2_real) is <=_B KL2(p,q): the single-side upper envelope          *)
(*   vb_ln2_upper_env chains with the Section 3 cap up to 18/25, and         *)
(*   vb_vajda_sat lifts 18/25 under the TV^2 premise; pnt_le_b_trans        *)
(*   welds the two legs.                                                     *)
(* ========================================================================= *)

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
Qed.

(* ========================================================================= *)
(* Section 5: assumption audit (one line per item of this piece).            *)
(* ========================================================================= *)

Print Assumptions vjc_kl_term_self.
Print Assumptions vjc_l2hi9_cap_T.
Print Assumptions vjc_l2hi9_cap_le_b.
Print Assumptions vjc_vajda_sat_log2_direct.
