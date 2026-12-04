(* ========================================================================== *)
(* Module   : uabl_attn_full_instance                                        *)
(* Mission. Single-entry aggregate instance for the bounded-softmax           *)
(*            attention interface: one Require Import line puts all 19       *)
(*            field faces under the uabl_ prefix -- six expf slots, three    *)
(*            honest-interface faces (swap/abs/lpc), two-point world data    *)
(*            with certificates, and two interface-layer conditional faces   *)
(*            discharged by the fa53 supply under a DecidableOrder instance. *)
(* Dependencies. S01_BaseRing, fa53_compat_abs (abstract layer; the RI/DO    *)
(*            section precedes the concrete Requires per the landed          *)
(*            PA_UpAblD2_AbsLeId_RI_DO placement); aggregate namespace       *)
(*            S02_CauchyComplete..S15_TailFEPUp, AttnDoeblin; providers      *)
(*            UpReqConcFin2, UpReqConcB1, UpAblD1_expf_pack, UpReqSampling;  *)
(*            Stdlib List.                                                   *)
(* References. Provider faces: UpAblD1_expf_pack:38-84 (uabd1x slots),       *)
(*            UpReqConcFin2:75-118 and :498 (cf2 slots), UpReqConcB1:124,    *)
(*            S07_RealSetoidExpLog:6681, fa53_compat_abs:117/:160;           *)
(*            carriers S02_CauchyComplete:511-587, S03_QExp:6805, S01.       *)
(* Constructivity. All 22 statement faces are Set-carried: order faces are   *)
(*            real_lt/real_le/real_eq built over QltT on Q, Id is the        *)
(*            Set-level identity of S01, enum_ne mirrors the landed Set-     *)
(*            level Not face of UpReqConcFin2 (a function into Empty_set,    *)
(*            Set-sorted); the QltT-inside-sigT shapes are the landed        *)
(*            providers' existing forms. Zero Prop statements, zero axioms,  *)
(*            zero admits; every item is a transparent Definition by direct  *)
(*            provider reference, no Qed anywhere in the file.               *)
(* Build. rocq c -native-compiler no -q -Q <tree root> ""                    *)
(*            uabl_attn_full_instance.v (single shot, this directory).       *)
(* ========================================================================== *)
From Stdlib Require Import List.
Import ListNotations.

(* ---- Abstract interface layer: the RI/DO section is stated before any   ---- *)
(* ---- concrete-layer Require so the bare field tokens lt/le/plus/zero    ---- *)
(* ---- resolve to the S01 interface fields, not to concrete abbreviations.---- *)
Require Export S01_BaseRing.
Require Import fa53_compat_abs.

(* ============================================================ *)
(* Part E: interface-layer conditional faces. Any model carrying *)
(*   a DecidableOrder instance instantiates both on the spot.    *)
(* ============================================================ *)

Section UablIdFaceDischarge.

Context {RI : RealInterfaceEnhanced}.
Local Existing Instance RI_base.
Context {DO : DecidableOrder RI}.

Definition uabl_bs_abs_id :
  forall a : R, le zero a -> Id (abs a) a := @fa53_abs_ge_zero_id_dec RI DO.

Definition uabl_bs_lpc_id :
  forall a b c d : R, lt a b -> le c d -> lt (plus a c) (plus b d)
  := @fa53_lt_plus_compat_lt_le_dec RI DO.

End UablIdFaceDischarge.

(* ============================================================ *)
(* Single-entry aggregate namespace: downstream Require Import   *)
(* uabl_attn_full_instance gets every namespaced module below.   *)
(* ============================================================ *)
Require Export S02_CauchyComplete.
Require Export S03_QExp.
Require Export S04_RealExpLogConv.
Require Export S05_AlignmentGRPO.
Require Export S06_DiffSamplingGibbs.
Require Export S07_RealSetoidExpLog.
Require Export S08_RealMainlineDPO.
Require Export S09_EntropyReal.
Require Export S10_KVQuantTrig.
Require Export S11_TP3B5.
Require Export S12_B5RecycleSF.
Require Export S13_NLiveAudit.
Require Export S14_B5BatchBlock.
Require Export S15_TailFEPUp.
Require Export AttnDoeblin.
Require Export UpReqConcFin2.
Require Export UpReqConcB1.
Require Export UpAblD1_expf_pack.
Require Export UpReqSampling.

(* ============================================================ *)
(* Part A: expf family on the Cauchy-real carrier, the five      *)
(*   certificate slots named line by line (UpAblD1_expf_pack).   *)
(* ============================================================ *)

Definition uabl_expf : Real -> Real := uabd1x_expf.

Definition uabl_expf_pos :
  forall x : Real, real_lt real_zero (uabl_expf x) := uabd1x_expf_pos.

Definition uabl_expf_zero :
  real_eq (uabl_expf real_zero) real_one := uabd1x_expf_zero.

Definition uabl_expf_plus :
  forall a b : Real,
    real_eq (uabl_expf (real_plus a b)) (real_mult (uabl_expf a) (uabl_expf b))
  := uabd1x_expf_plus.

Definition uabl_expf_mono_lt :
  forall a b : Real, real_lt a b -> real_lt (uabl_expf a) (uabl_expf b)
  := uabd1x_expf_mono_lt.

Definition uabl_expf_mono_le :
  forall a b : Real, real_le a b -> real_le (uabl_expf a) (uabl_expf b)
  := uabd1x_expf_mono_le.

(* ============================================================ *)
(* Part B: the three honest-interface faces at the concrete      *)
(*   layer, unconditional (zero DecidableOrder premise).         *)
(* ============================================================ *)

Definition uabl_bs_swap :
  forall f : bool -> bool -> Real,
    real_eq (cf2_sumf (fun s : bool => cf2_sumf (fun s' : bool => f s s')))
            (cf2_sumf (fun s' : bool => cf2_sumf (fun s : bool => f s s')))
  := cf2_bs_swap.

Definition uabl_bs_abs :
  forall a : Real, real_le real_zero a -> real_eq (real_abs a) a
  := cb1_bs_abs.

Definition uabl_bs_lpc :
  forall a b c d : Real,
    real_lt a b -> real_le c d -> real_lt (real_plus a c) (real_plus b d)
  := real_lt_plus_compat_lt_le.

(* ============================================================ *)
(* Part C: world-data slots and certificates of the two-point    *)
(*   bool world (all direct cf2 references of UpReqConcFin2).    *)
(* ============================================================ *)

Definition uabl_sumf (f : bool -> Real) : Real := cf2_sumf f.

Definition uabl_enum : list bool := cf2_enum2.

Definition uabl_enum_ne := cf2_enum_ne.

Definition uabl_temp : Real := cf2_temp.

Definition uabl_temp_pos := cf2_temp_pos.

Definition uabl_Delta : Real := cf2_Delta.

Definition uabl_Delta_pos := cf2_Delta_pos.

Definition uabl_z : bool -> bool -> Real := cf2_z.

Definition uabl_z_lb := cf2_z_lb.

Definition uabl_z_ub := cf2_z_ub.

Definition uabl_sum_eq_list := cf2_sum_eq_list.

(* ============================================================ *)
(* Evidence section: assumption audit, one line per face, then   *)
(* the extraction witness of the value-carrier faces.            *)
(* ============================================================ *)

Print Assumptions uabl_expf.
Print Assumptions uabl_expf_pos.
Print Assumptions uabl_expf_zero.
Print Assumptions uabl_expf_plus.
Print Assumptions uabl_expf_mono_lt.
Print Assumptions uabl_expf_mono_le.
Print Assumptions uabl_bs_swap.
Print Assumptions uabl_bs_abs.
Print Assumptions uabl_bs_lpc.
Print Assumptions uabl_sumf.
Print Assumptions uabl_enum.
Print Assumptions uabl_enum_ne.
Print Assumptions uabl_temp.
Print Assumptions uabl_temp_pos.
Print Assumptions uabl_Delta.
Print Assumptions uabl_Delta_pos.
Print Assumptions uabl_z.
Print Assumptions uabl_z_lb.
Print Assumptions uabl_z_ub.
Print Assumptions uabl_sum_eq_list.
Print Assumptions uabl_bs_abs_id.
Print Assumptions uabl_bs_lpc_id.

From Stdlib Require Import Extraction.
Separate Extraction uabl_expf uabl_bs_abs uabl_bs_lpc uabl_enum uabl_temp
  uabl_Delta uabl_z.
