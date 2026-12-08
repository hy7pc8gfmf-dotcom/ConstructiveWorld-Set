(* ========================================================================= *)
(* Module   : abl_tail_supply_65 *)
(* Mission.   Slot-input supply theorems for three abstract finite-sum consumers, *)
(*            closed-form at the concrete [Real] carrier: the four sum-machine slots *)
(*            (extensionality, left linearity, additivity, strict positivity on a *)
(*            cons witness) of the temperature-weighted softmax consumer, *)
(*            discharged at [sumd_sumf]; the same four slots for the two second-law *)
(*            consumers, discharged at the list fold [real_list_sum]; the Real *)
(*            specialization of [log (inv x) == -log x]; and the two fold equations *)
(*            (nil and cons) that present [real_list_sum] as the abstract fold. *)
(* Dependencies. S01..S15 base chain, UpReqSumD ([sumd_sumf], *)
(*            [sumd_sum_ext], [sumd_sum_linear], [sumd_sum_add], *)
(*            [sumd_list_sum_pos_cons]), S08_RealMainlineDPO ([real_list_sum] *)
(*            family, [real_log_inv_one_inv]); landed consumer modules Arch_PA_02, *)
(*            PA_ToyR_SecondLawConsume, Arch_PA_04, UpAblAbsSumLeB2; Stdlib List. *)
(* References. Statement names carried verbatim from the upstream *)
(*            same-named module; carrier faces re-anchored to the Set-level *)
(*            [real_eq]/[real_lt] forms of this tree. *)
(* Constructivity. Every statement is Set-carried: equality face [real_eq], order *)
(*            faces [real_lt]/[real_le] (per-eps witness data); no statement carries a *)
(*            Prop component, and all eleven theorems close with [Defined] (transparent *)
(*            witnesses): zero axioms, zero admits, zero classical logic, zero Qed. *)
(* Build.     rocq c -native-compiler no -q -Q <library root> "" *)
(*            abl_tail_supply_65.v *)
(* ========================================================================= *)

From Stdlib Require Import List.
Import ListNotations.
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
Require Import UpReqSumD.
Require Import Arch_PA_02.
Require Import PA_ToyR_SecondLawConsume.
Require Import Arch_PA_04.
Require Import UpAblAbsSumLeB2.

(* ============================================================ *)
(* Part 1. The four sum-machine slots of the temperature-        *)
(* weighted softmax consumer, discharged at the enumerated       *)
(* sum operator [sumd_sumf] over an explicit token enumeration.  *)
(* ============================================================ *)

Theorem tsp_tsi_sum_ext :
  forall (Token : Set) (enum : list Token) (f g : Token -> Real),
    (forall w : Token, real_eq (f w) (g w)) ->
    real_eq (sumd_sumf Token enum f) (sumd_sumf Token enum g).
Proof.
  intros Token enum f g H.
  exact (sumd_sum_ext Token enum f g H).
Defined.

Theorem tsp_tsi_sum_linear :
  forall (Token : Set) (enum : list Token) (a : Real) (f : Token -> Real),
    real_eq (sumd_sumf Token enum (fun w : Token => real_mult a (f w)))
            (real_mult a (sumd_sumf Token enum f)).
Proof.
  intros Token enum a f.
  exact (sumd_sum_linear Token enum a f).
Defined.

Theorem tsp_tsi_sum_add :
  forall (Token : Set) (enum : list Token) (f g : Token -> Real),
    real_eq (sumd_sumf Token enum (fun w : Token => real_plus (f w) (g w)))
            (real_plus (sumd_sumf Token enum f) (sumd_sumf Token enum g)).
Proof.
  intros Token enum f g.
  exact (sumd_sum_add Token enum f g).
Defined.

Theorem tsp_tsi_sum_pos_cons :
  forall (Token : Set) (f : Token -> Real) (w : Token) (rest : list Token),
    (forall s : Token, real_lt real_zero (f s)) ->
    real_lt real_zero (sumd_list_sum Token f (w :: rest)).
Proof.
  intros Token f w rest H.
  exact (sumd_list_sum_pos_cons Token f w rest H).
Defined.

(* ============================================================ *)
(* Part 2. The four sum-machine slots of the second-law          *)
(* consumers, discharged at the list fold [real_list_sum] over   *)
(* an abstract state type.                                       *)
(* ============================================================ *)

Theorem tsp_slc_sum_ext :
  forall (S : Type) (f g : S -> Real) (en : list S),
    (forall s : S, real_eq (f s) (g s)) ->
    real_eq (real_list_sum S f en) (real_list_sum S g en).
Proof.
  intros S f g en H.
  exact (real_list_sum_ext S f g en H).
Defined.

Theorem tsp_slc_sum_linear :
  forall (S : Type) (a : Real) (f : S -> Real) (en : list S),
    real_eq (real_list_sum S (fun s : S => real_mult a (f s)) en)
            (real_mult a (real_list_sum S f en)).
Proof.
  intros S a f en.
  exact (real_list_sum_linear S a f en).
Defined.

Theorem tsp_slc_sum_add :
  forall (S : Type) (f g : S -> Real) (en : list S),
    real_eq (real_list_sum S (fun s : S => real_plus (f s) (g s)) en)
            (real_plus (real_list_sum S f en) (real_list_sum S g en)).
Proof.
  intros S f g en.
  exact (real_list_sum_add S f g en).
Defined.

Theorem tsp_slc_sum_pos_cons :
  forall (S : Type) (f : S -> Real) (w : S) (rest : list S),
    (forall s : S, real_lt real_zero (f s)) ->
    real_lt real_zero (real_list_sum S f (w :: rest)).
Proof.
  intros S f w rest H.
  apply (real_list_sum_pos S f (w :: rest) H).
  discriminate.
Defined.

(* ============================================================ *)
(* Part 3. The Real specialization of the reciprocal logarithm   *)
(* identity [log (1/x) == -log x].                               *)
(* ============================================================ *)

Theorem tsp_log_inv_one_inv_real :
  forall (x : Real) (Hx : real_lt real_zero x)
         (Hi : real_lt real_zero (real_inv_pos x Hx)),
    real_eq (real_log (real_inv_pos x Hx) Hi) (real_opp (real_log x Hx)).
Proof.
  intros x Hx Hi.
  exact (real_log_inv_one_inv x Hx Hi).
Defined.

(* ============================================================ *)
(* Part 4. The two fold equations presenting [real_list_sum] as  *)
(* the abstract fold operator of the absolute-value consumers.   *)
(* ============================================================ *)

Theorem tsp_sumL_nil_eq :
  forall (X : Type) (f : X -> Real),
    real_eq (real_list_sum X f nil) real_zero.
Proof.
  intros X f.
  exact (real_eq_refl (real_list_sum X f nil)).
Defined.

Theorem tsp_sumL_cons_eq :
  forall (X : Type) (f : X -> Real) (w : X) (rest : list X),
    real_eq (real_list_sum X f (w :: rest))
            (real_plus (f w) (real_list_sum X f rest)).
Proof.
  intros X f w rest.
  exact (real_eq_refl (real_list_sum X f (w :: rest))).
Defined.

(* ============================================================ *)
(* Part 5. Assumption audit: one line per exported theorem.      *)
(* ============================================================ *)

Print Assumptions tsp_tsi_sum_ext.
Print Assumptions tsp_tsi_sum_linear.
Print Assumptions tsp_tsi_sum_add.
Print Assumptions tsp_tsi_sum_pos_cons.
Print Assumptions tsp_slc_sum_ext.
Print Assumptions tsp_slc_sum_linear.
Print Assumptions tsp_slc_sum_add.
Print Assumptions tsp_slc_sum_pos_cons.
Print Assumptions tsp_log_inv_one_inv_real.
Print Assumptions tsp_sumL_nil_eq.
Print Assumptions tsp_sumL_cons_eq.
