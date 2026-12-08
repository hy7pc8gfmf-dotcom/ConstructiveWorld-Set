(* ========================================================================= *)
(* Module   : UpAblP1_SqrtfCauchy_four_slots                                 *)
(* Mission. Statement-family                                                 *)
(* carrier for eight faces: the mixed-order addition-preservation            *)
(* family (strict-weak form, log well-definedness along positivity           *)
(* premises, the log/exp_neg left-inverse identity, the weak-strict form) and*)
(* four interface-slot restatements of the square root development (metric   *)
(* a b == |a-b|, |t| <= t + eps, 1 < 1+1, strict-weak addition preservation).*)
(* Dependencies. S01_BaseRing .. S15_TailFEPUp, SqrtfCauchyDischarge         *)
(* (sfcx_metric_abs_slot/sfcx_abs_le_plus_eps_slot/sfcx_lt_one_two_slot),    *)
(* S07 interface module RealInterfaceEnhancedMod (instance RealEnhancedReal);*)
(* UpReqRealLtShiftBridge (rlsb_lt_plus_compat_lt_le), UpReqAlgebra          *)
(* (req_lt_plus_compat_le_lt/req_minus); Stdlib QArith/Extraction.           *)
(* References. Statement faces                                               *)
(* verbatim from the same-named source-tree host modulo carrier completion;  *)
(* slot spelling follows SqrtfCauchy (Notation re-point to the concrete      *)
(* carriers at the file head; bodies fed by carrier-annotated faces).        *)
(* Constructivity. Every                                                     *)
(* face is Set-carried: req/lt/le resolve to the S02 informative carriers    *)
(* real_eq/real_lt/real_le (head Notation re-point); zero Prop statements,   *)
(* zero axioms, zero admits; all eight faces close Defined (no pure-Prop     *)
(* bridges, hence no Qed); one extraction self-check lists all eight.        *)
(* Build. rocq c -native-compiler no -q -Q <Set tree root> ""                *)
(* UpAblP1_SqrtfCauchy_four_slots.v (single shot, this directory as workdir).*)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith.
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
Require Import UpReqRealLtShiftBridge.
Require Import UpReqAlgebra.
Require Import SqrtfCauchyDischarge.
Import RealInterfaceEnhancedMod.

(* Carrier pinning, SqrtfCauchy style: the statement faces below keep    *)
(* their source spelling, and the relation/operation tokens are re-poi-  *)
(* nted here to the concrete informative carriers (the values of the     *)
(* RealEnhancedReal fields), so every face elaborates on the real_*      *)
(* layer and both sides of each restatement extract as one type.         *)
Notation req := real_eq.
Notation lt := real_lt.
Notation le := real_le.
Notation zero := real_zero.
Notation one := real_one.
Notation plus := real_plus.
Notation abs := real_abs.
Notation metric := real_metric.
Notation log := real_log.
Notation log_inv := real_log_inv.
Notation exp_neg := real_exp_neg.
Notation exp_neg_pos := real_exp_neg_pos.

(* ================= Section 1: the mixed-order family ================= *)

(* Slot 1 instance discharge: strict-weak addition preservation on the   *)
(* Real instance. The seed rlsb_lt_plus_compat_lt_le is statement-wise   *)
(* the same face, so the slot closes by one restatement step.            *)
Definition sbd_req_lt_plus_compat_lt_le :
  forall a b c d : Real, lt a b -> le c d -> lt (plus a c) (plus b d)
  := rlsb_lt_plus_compat_lt_le.

(* Slot 2 instance discharge: log respects the identity carrier along    *)
(* the strict positivity premises; real_log_wd is statement-wise the     *)
(* same face on the Real instance, so the slot is one substitution.      *)
Definition sbd_log_req_compat :
  forall (x y : Real) (Hx : lt zero x) (Hy : lt zero y),
    req x y -> req (log x Hx) (log y Hy)
  := real_log_wd.

(* Slot 3: the log/exp_neg left-inverse identity. Chain: log_inv y ==    *)
(* -log y (real_log_inv_log, definitional), minus transport              *)
(* (RealSetoid.real_eq_opp_compat) eats log(e^{-x}) == -x                 *)
(* (real_log_exp_neg), and -(-x) == x (real_opp_opp) closes.             *)
Theorem sbd_log_inv_exp_neg_req : forall x : Real,
  req (log_inv (exp_neg x) (exp_neg_pos x)) x.
Proof.
  intro x.
  apply (real_eq_trans
           (real_log_inv (real_exp_neg x) (real_exp_neg_pos x))
           (real_opp (real_opp x))
           x).
  - apply (real_eq_trans
             (real_log_inv (real_exp_neg x) (real_exp_neg_pos x))
             (real_opp (real_log (real_exp_neg x) (real_exp_neg_pos x)))
             (real_opp (real_opp x))).
    + exact (real_log_inv_log (real_exp_neg x) (real_exp_neg_pos x)).
    + exact (RealSetoid.real_eq_opp_compat
               (real_log (real_exp_neg x) (real_exp_neg_pos x))
               (real_opp x) (real_log_exp_neg x)).
  - exact (real_opp_opp x).
Defined.

(* Slot 4 companion: the weak-strict form feeds the discharged slot 1    *)
(* face into the algebra bridge, closing the strict-order pair with no   *)
(* new assumptions.                                                      *)
Definition sbd_req_lt_plus_compat_le_lt :
  forall a b c d : Real, le a b -> lt c d -> lt (plus a c) (plus b d)
  := req_lt_plus_compat_le_lt sbd_req_lt_plus_compat_lt_le.

(* ================= Section 2: the interface-slot family ================= *)

Theorem uabp1_sfc_metric_abs_slot :
  forall a b : Real,
  req (metric a b)
      (abs (req_minus a b)).
Proof. exact sfcx_metric_abs_real. Defined.

Theorem uabp1_sfc_abs_le_plus_eps_slot :
  forall t : Real,
  le zero t ->
  forall eps : Real,
  lt zero eps ->
  le (abs t) (plus t eps).
Proof. exact sfcx_abs_le_plus_eps_real. Defined.

Theorem uabp1_sfc_lt_one_two_slot :
  lt one (plus one one).
Proof. exact rlsb_lt_one_two. Defined.

Theorem uabp1_sfc_lt_plus_compat_lt_le_slot :
  forall a b c d : Real,
  lt a b ->
  le c d ->
  lt (plus a c) (plus b d).
Proof. exact sbd_req_lt_plus_compat_lt_le. Defined.

(* Extraction self-check: the eight faces in one command; the OCaml      *)
(* output must stay magic-free.                                          *)
Extraction "uabp1s1_G3_four.ml" sbd_req_lt_plus_compat_lt_le
  sbd_log_req_compat sbd_log_inv_exp_neg_req sbd_req_lt_plus_compat_le_lt
  uabp1_sfc_metric_abs_slot uabp1_sfc_abs_le_plus_eps_slot
  uabp1_sfc_lt_one_two_slot uabp1_sfc_lt_plus_compat_lt_le_slot.

(* ================= Assumption audit: eight Closed lines ================ *)

Print Assumptions sbd_req_lt_plus_compat_lt_le.
Print Assumptions sbd_log_req_compat.
Print Assumptions sbd_log_inv_exp_neg_req.
Print Assumptions sbd_req_lt_plus_compat_le_lt.
Print Assumptions uabp1_sfc_metric_abs_slot.
Print Assumptions uabp1_sfc_abs_le_plus_eps_slot.
Print Assumptions uabp1_sfc_lt_one_two_slot.
Print Assumptions uabp1_sfc_lt_plus_compat_lt_le_slot.
