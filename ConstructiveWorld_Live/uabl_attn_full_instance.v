(* ========================================================================= *)
(* Module   : uabl_attn_full_instance                                        *)
(* Mission. Single-entry export surface for the nineteen BoundedSoftmax      *)
(*   interface fields over the two-point (Fin2) world: the expf family on    *)
(*   the Cauchy real carrier, three honest-interface facts, and the world    *)
(*   data slots with their certificates, all named with the uabl_ prefix,    *)
(*   plus two Id-face theorems discharged conditionally on a decidable       *)
(*   order instance.                                                         *)
(* Dependencies. Stdlib List and Extraction; upstream Set modules            *)
(*   S01_BaseRing through S15_TailFEPUp, AttnDoeblin, UpReqConcFin2,         *)
(*   UpReqConcB1, UpAblD1_expf_pack, UpReqSampling, fa53_compat_abs.         *)
(* References. UpReqConcB1 for the unconditional absolute-value face;        *)
(*   UpAblD1_expf_pack for the expf certificates; S07_RealSetoidExpLog for   *)
(*   the Cauchy real carrier.                                                *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" uabl_attn_full_instance.v *)
(* ========================================================================= *)

From Stdlib Require Import List.
Import ListNotations.

(* Single-entry Export face: one downstream Require Import line of this     *)
(* module brings in every namespace below and all nineteen named fields.    *)
Require Export S01_BaseRing.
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

(* Source module for the conditional-form discharge (used in Section 5);    *)
(* the Require lines of this file are kept unchanged.                       *)
Require Import fa53_compat_abs.

(* ============================================================ *)
(* Section 1: roster lines 1-6, the expf family on the          *)
(*   Cauchy real_exp carrier, five certificates named in full.  *)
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
(* Section 2: roster lines 7-9, three honest-interface facts    *)
(*   supplied unconditionally at the concrete layer, with no    *)
(*   decidable-order premise.                                   *)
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
(* Section 3: roster lines 10-19, world data slots with their   *)
(*   certificates over the Fin2 world, all direct cf2 reuses.   *)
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
(* Section 4: single-object packing note. The nineteen fields   *)
(*   are supplied as named uabl_-prefixed lines in Sections      *)
(*   1-3 above; a consumer takes them one line at a time through *)
(*   Check or argument positions, so no nested packed record is  *)
(*   built and every statement stays byte-identical to its       *)
(*   upstream source, with zero face-conversion overhead.        *)
(*                                                              *)
(* Section 5: Id-face conditional discharge. The two Id-face    *)
(*   slots (bs_abs, bs_lpc) are stated with the decidable-order *)
(*   premise carried explicitly. Any model equipped with a      *)
(*   DecidableOrder instance takes this file plus the RI and DO *)
(*   arguments and both slots discharge with no proof body. No  *)
(*   global decidable-order instance is built here for the      *)
(*   Cauchy real carrier; the value-layer slots bs_abs and      *)
(*   bs_lpc are already supplied unconditionally in Section 2,  *)
(*   and the Id-face forms stay conditional on an instance      *)
(*   given by the consumer.                                     *)
(* ============================================================ *)

Section UablIdFaceDischarge.

Context {RI : RealInterfaceEnhanced}.
Local Existing Instance RI_base.
Context {DO : DecidableOrder RI}.

Theorem uabl_bs_abs_id :
  forall a : S01_BaseRing.R, le zero a -> Id (abs a) a.
Proof.
  intros a Ha.
  exact (@fa53_abs_ge_zero_id_dec RI DO a Ha).
Defined.

Theorem uabl_bs_lpc_id :
  forall a b c d : S01_BaseRing.R,
    lt a b -> le c d -> lt (plus a c) (plus b d).
Proof.
  intros a b c d Hab Hcd.
  exact (@fa53_lt_plus_compat_lt_le_dec RI DO a b c d Hab Hcd).
Defined.

End UablIdFaceDischarge.

(* ============================================================ *)
(* Evidence: Print Assumptions readings for the Id-face         *)
(*   theorems and the exported certificates, followed by        *)
(*   Separate Extraction of the value layer.                    *)
(* ============================================================ *)

Print Assumptions uabl_bs_abs_id.
Print Assumptions uabl_bs_lpc_id.
Print Assumptions uabl_expf_pos.
Print Assumptions uabl_bs_abs.

From Stdlib Require Import Extraction.
Separate Extraction uabl_expf uabl_bs_abs uabl_bs_lpc uabl_enum uabl_temp uabl_Delta uabl_z.
