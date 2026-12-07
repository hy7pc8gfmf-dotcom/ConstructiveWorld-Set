(* ===================================================================== *)
(* Module   : planb4_calib_chain_host_n19                                  *)
(* Mission. The two channel anchors of the calibration chain at window     *)
(*   point n = 19: the numerator of the assembled rational value           *)
(*   planb4_abqA 19 coincides with the tabulated integer planb3_g1_A 19,   *)
(*   and likewise for the s-channel twin B.  Each anchor is the boolean    *)
(*   integer comparison Z.eqb (Qnum (planb4_abqX 19)) (planb3_g1_X 19)     *)
(*   carried on the Set-level identity carrier zzId; each proof rewrites   *)
(*   the assembled value onto the explicit integer literal certified at    *)
(*   the chain tail and closes with one concrete integer comparison.       *)
(* Dependencies. zzm1_gauss (zzId, zzIdR); planb4_g1_ab_def (planb4_abqA,  *)
(*   planb4_abqB); planb3_g1_calib (planb3_g1_A/B tables);                 *)
(*   planb4_calib_chain_glue_qred (carrier bridges);                       *)
(*   planb4_calib_chain_build_n19 (pb4cwin_abqAeq_n19, pb4cwin_abqBeq_n19, *)
(*   pb4cwin_litA_n19, pb4cwin_litB_n19); Stdlib QArith, ZArith.           *)
(* References. planb4_calib_chain_build_n19.v (anchor certificates, the    *)
(*   use-site carrier projection form); planb4_calib_chain_glue_qred.v     *)
(*   (zzId canonicalization bridges).                                      *)
(* Constructivity. Both statement faces are Set-carried on zzId; the       *)
(*   predicate positions use the decidable boolean comparator Z.eqb.       *)
(*   Zero Prop statement atoms; the only Prop equality (eq_refl) lives     *)
(*   inside the proof bodies, as the one-step carrier projection of the    *)
(*   imported certificate.  Both certificates close with Defined, so the   *)
(*   anchor evidence stays transparent and extractable; no Qed face and    *)
(*   no pure-Prop bridge face exists in this file.  vm_compute is          *)
(*   confined to the concrete index-19 pins.                               *)
(* Build. rocq c -native-compiler no -q -Q <module tree                    *)
(*   ConstructiveWorld_Live> "" planb4_calib_chain_host_n19.v (Rocq        *)
(*   9.3.0).                                                               *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith ZArith.ZArith.
Require Import zzm1_gauss.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_glue_qred.
Require Import planb4_calib_chain_build_n19.

(* A-channel anchor: the assembled numerator lands on the frozen table row. *)
Lemma pb4cwin_ab_Acal_n19 :
  zzId (Z.eqb (Qnum (planb4_abqA 19)) (planb3_g1_A 19)) true.
Proof.
  rewrite (match pb4cwin_abqAeq_n19 in zzId _ y'
           return Qnum (planb4_abqA 19) = Qnum y' with
           | zzIdR => eq_refl end).
  vm_compute. exact zzIdR.
Defined.

(* B-channel anchor: the s-channel twin. *)
Lemma pb4cwin_ab_Bcal_n19 :
  zzId (Z.eqb (Qnum (planb4_abqB 19)) (planb3_g1_B 19)) true.
Proof.
  rewrite (match pb4cwin_abqBeq_n19 in zzId _ y'
           return Qnum (planb4_abqB 19) = Qnum y' with
           | zzIdR => eq_refl end).
  vm_compute. exact zzIdR.
Defined.

(* Assumption audit: both anchors of this file. *)
Print Assumptions pb4cwin_ab_Acal_n19.
Print Assumptions pb4cwin_ab_Bcal_n19.
