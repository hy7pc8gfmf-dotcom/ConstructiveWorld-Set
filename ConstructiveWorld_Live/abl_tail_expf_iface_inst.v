(* ========================================================================= *)
(* Module   : abl_tail_expf_iface_inst                                      *)
(* Mission. Instantiates the five-slot exponential interface at the named   *)
(*   enhanced real structure: the exponential family (positivity, unit      *)
(*   value, additivity, strict and weak monotonicity) is bound to the       *)
(*   concrete interface, four world data constants are re-exported, two     *)
(*   setoid mirror lemmas restate the low and high temperature bounds with  *)
(*   an equality slot, and nine low and high bounds are instantiated, each  *)
(*   giving a lower value strictly below one and an upper value strictly    *)
(*   above one.                                                             *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp,                *)
(*   S07_RealSetoidExpLog, UpAblD1_expf_pack, UpReqConcFin2,                *)
(*   ToyR_UpAblP7_LoHiSqueeze, ToyR_UpAblP7_LoHiCross.                      *)
(* References. The five-slot exponential pack of UpAblD1_expf_pack; the     *)
(*   named-slot style of uabl_attn_full_instance; the source bounds in      *)
(*   Paper7Ablation and P7BoundedSoftmaxDeep.                               *)
(* Constructivity. All conclusions live in Set; proofs are constructive,    *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.     *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" abl_tail_expf_iface_inst.v *)
(* ========================================================================= *)
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
Require Import UpAblD1_expf_pack.
Require Import UpReqConcFin2.
Require Import ToyR_UpAblP7_LoHiSqueeze.
Require Import ToyR_UpAblP7_LoHiCross.

(* ============================ Section 1 ================================== *)
(* Two mirror lemmas over the enhanced real setoid. The statement shapes    *)
(* follow the Paper7Ablation and P7BoundedSoftmaxDeep source forms, with    *)
(* the exponential unit value carried by the setoid equality instead of     *)
(* the identity type. The carrier is the concrete Real of S01_BaseRing,     *)
(* with the interface fields resolving to their concrete delta-equal        *)
(* values, as in the receiver host modules. Both proofs are direct          *)
(* one-term arguments over these fields.                                    *)
(* ========================================================================= *)

Section TpeiMirror.

(* Projection bank over the RIS interface, in the style of the receiver     *)
(* hosts: each name carries the field value of the unique global instance   *)
(* in its concrete delta-equal form, so the statements keep the verbatim    *)
(* statement face of the source text. *)
Let zero : Real := real_zero.
Let one : Real := real_one.
Let mult : Real -> Real -> Real := real_mult.
Let opp : Real -> Real := real_opp.
Let lt : Real -> Real -> Set := real_lt.
Let req : Real -> Real -> Set := real_eq.
Let req_sym := real_eq_sym.
Let req_trans := real_eq_trans.
Let mult_comm := real_mult_comm.
Let mult_zero := real_mult_zero.
Let mult_positive := real_mult_positive.
Let lt_id_l := RealSetoid.real_lt_id_l.
Let lt_id_r := RealSetoid.real_lt_id_r.
Let lt_mult_compat := (fun a b c Hc Hab => real_mult_lt_compat a b c Hab Hc).
Let lt_zero_opp := real_lt_zero_opp.
Let inv_pos : forall x : Real, lt zero x -> Real := real_inv_pos.
Let inv_pos_pos := real_inv_pos_pos.

(* Mirror 1: the low temperature bound with the unit slot in setoid         *)
(* equality form (seven explicit arguments in the source order).            *)
Theorem tpei_p7a_lo_lt_one_req :
  forall (Delta : Real) (Delta_pos : lt zero Delta)
         (expf : Real -> Real)
         (expf_zero : req (expf zero) one)
         (expf_mono_lt : forall a b : Real, lt a b -> lt (expf a) (expf b))
         (invT : Real),
  lt zero invT -> lt (expf (mult invT (opp Delta))) one.
Proof.
  intros Delta Delta_pos expf expf_zero expf_mono_lt invT Hin.
  assert (Hond := lt_zero_opp Delta Delta_pos).
  (* mult invT (opp Delta) is negative: reorder to mult (opp Delta) invT    *)
  (* below zero, then collapse mult zero invT to zero.                      *)
  assert (Hm : lt (mult (opp Delta) invT) zero).
  { apply (lt_id_r (mult (opp Delta) invT) (mult zero invT) zero
             (req_trans (mult zero invT) (mult invT zero) zero
                (mult_comm zero invT) (mult_zero invT))).
    exact (lt_mult_compat (opp Delta) zero invT Hin Hond). }
  apply (lt_id_r (expf (mult invT (opp Delta))) (expf zero) one expf_zero).
  apply (expf_mono_lt (mult invT (opp Delta)) zero).
  apply (lt_id_l (mult invT (opp Delta)) (mult (opp Delta) invT) zero
           (mult_comm invT (opp Delta))).
  exact Hm.
Defined.

(* Mirror 2: the high temperature bound with the unit slot in setoid        *)
(* equality form (eight fully explicit arguments). The proof composes       *)
(* symmetry of the unit value with strict monotonicity and positivity of    *)
(* the product of two positive factors.                                     *)
Theorem tpei_p7d_hi_gt_one_req :
  forall (temp : Real) (temp_pos : lt zero temp) (Delta : Real) (Delta_pos : lt zero Delta)
         (expf : Real -> Real) (expf_pos : forall x : Real, lt zero (expf x))
         (expf_zero : req (expf zero) one)
         (expf_mono_lt : forall a b : Real, lt a b -> lt (expf a) (expf b)),
  lt one (expf (mult (inv_pos temp temp_pos) Delta)).
Proof.
  intros temp temp_pos Delta Delta_pos expf expf_pos expf_zero expf_mono_lt.
  exact (lt_id_l one (expf zero) (expf (mult (inv_pos temp temp_pos) Delta))
           (req_sym (expf zero) one expf_zero)
           (expf_mono_lt zero (mult (inv_pos temp temp_pos) Delta)
              (mult_positive (inv_pos temp temp_pos) Delta (inv_pos_pos temp temp_pos) Delta_pos))).
Defined.

End TpeiMirror.

(* ============================ Section 2 ================================== *)
(* Named slots of the exponential family, each defined by direct reference  *)
(* to the corresponding root slot of the five-slot pack, so every statement *)
(* below matches its upstream statement directly, with no conversion layer. *)
(* ========================================================================= *)

Definition tpei_expf : Real -> Real := uabd1x_expf.

Definition tpei_expf_pos :
  forall x : Real, real_lt real_zero (tpei_expf x) := uabd1x_expf_pos.

Definition tpei_expf_zero :
  real_eq (tpei_expf real_zero) real_one := uabd1x_expf_zero.

Definition tpei_expf_plus :
  forall a b : Real,
    real_eq (tpei_expf (real_plus a b)) (real_mult (tpei_expf a) (tpei_expf b))
  := uabd1x_expf_plus.

Definition tpei_expf_mono_lt :
  forall a b : Real, real_lt a b -> real_lt (tpei_expf a) (tpei_expf b)
  := uabd1x_expf_mono_lt.

Definition tpei_expf_mono_le :
  forall a b : Real, real_le a b -> real_le (tpei_expf a) (tpei_expf b)
  := uabd1x_expf_mono_le.

(* Unconditional supply at the concrete layer for the strict additivity     *)
(* tail argument consumed by tpei_uahl_omd_bounded and                      *)
(* tpei_uahlc_omd_bounded_one below.                                        *)
Definition tpei_lpc :
  forall a b c d : Real,
    real_lt a b -> real_le c d -> real_lt (real_plus a c) (real_plus b d)
  := real_lt_plus_compat_lt_le.

(* ============================ Section 3 ================================== *)
(* World data constants, re-exported by direct reference to the concrete    *)
(* records of UpReqConcFin2.                                                *)
(* ========================================================================= *)

Definition tpei_temp : Real := cf2_temp.

Definition tpei_temp_pos := cf2_temp_pos.

Definition tpei_Delta : Real := cf2_Delta.

Definition tpei_Delta_pos := cf2_Delta_pos.

(* ============================ Section 4 ================================== *)
(* The nine low and high bounds, each stated and proved at the named        *)
(* enhanced real instance RealInterfaceEnhancedMod.RealEnhancedReal with    *)
(* all arguments explicit. Statements are the concrete images of the        *)
(* receiver module forms; every proof is a single exact term. Where the     *)
(* minimal argument tables of the source lemmas allow it, the unused        *)
(* positivity slot stays out of the exported statement.                     *)
(* ========================================================================= *)

(* Concrete world abbreviations: inv_pos and one_pos projected from the     *)
(* named instance, with the unit and zero named at the instance level. *)
Definition tpei_invT : Real :=
  @RealInterfaceEnhancedMod.inv_pos RealInterfaceEnhancedMod.RealEnhancedReal tpei_temp tpei_temp_pos.

Definition tpei_lo : Real := tpei_expf (real_mult tpei_invT (real_opp tpei_Delta)).

Definition tpei_hi : Real := tpei_expf (real_mult tpei_invT tpei_Delta).

Definition tpei_invT_one : Real :=
  @RealInterfaceEnhancedMod.inv_pos RealInterfaceEnhancedMod.RealEnhancedReal real_one
    (@RealInterfaceEnhancedMod.one_pos RealInterfaceEnhancedMod.RealEnhancedReal).

Definition tpei_lo_one : Real :=
  tpei_expf (real_mult tpei_invT_one (real_opp real_one)).

Definition tpei_hi_one : Real := tpei_expf (real_mult tpei_invT_one real_one).

(* --- The six squeeze bounds --- *)

Theorem tpei_uahl_lo_lt_one_hi :
  And (real_lt tpei_lo real_one) (real_lt real_one tpei_hi).
Proof.
  exact (@uahl_lo_lt_one_hi tpei_temp tpei_temp_pos
           tpei_Delta tpei_Delta_pos tpei_expf tpei_expf_zero
           tpei_expf_mono_lt).
Defined.

Theorem tpei_uahl_lo_lt_hi : real_lt tpei_lo tpei_hi.
Proof.
  exact (@uahl_lo_lt_hi tpei_temp tpei_temp_pos
           tpei_Delta tpei_Delta_pos tpei_expf tpei_expf_zero
           tpei_expf_mono_lt).
Defined.

Theorem tpei_uahl_delta_star_bounded :
  And (real_lt real_zero (real_mult tpei_lo tpei_lo))
      (real_lt (real_mult tpei_lo tpei_lo) real_one).
Proof.
  exact (@uahl_delta_star_bounded tpei_temp tpei_temp_pos
           tpei_Delta tpei_Delta_pos tpei_expf tpei_expf_pos tpei_expf_zero
           tpei_expf_mono_lt).
Defined.

Theorem tpei_uahl_omd_bounded :
  And (real_lt real_zero (real_plus real_one (real_opp (real_mult tpei_lo tpei_lo))))
      (real_lt (real_plus real_one (real_opp (real_mult tpei_lo tpei_lo))) real_one).
Proof.
  exact (@uahl_omd_bounded tpei_lpc tpei_temp tpei_temp_pos
           tpei_Delta tpei_Delta_pos tpei_expf tpei_expf_pos tpei_expf_zero
           tpei_expf_mono_lt).
Defined.

Theorem tpei_uahl_omd_bounded_one :
  And (real_lt real_zero (real_plus real_one (real_opp (real_mult tpei_lo_one tpei_lo_one))))
      (real_lt (real_plus real_one (real_opp (real_mult tpei_lo_one tpei_lo_one)))
               real_one).
Proof.
  exact (@uahl_omd_bounded_one tpei_lpc tpei_expf
           tpei_expf_pos tpei_expf_zero tpei_expf_mono_lt).
Defined.

Theorem tpei_uahl_lo_lt_hi_one : real_lt tpei_lo_one tpei_hi_one.
Proof.
  exact (@uahl_lo_lt_hi_one tpei_expf tpei_expf_zero
           tpei_expf_mono_lt).
Defined.

(* --- The three cross bounds --- *)

Theorem tpei_uahlc_lo_lt_one_hi_one :
  And (real_lt tpei_lo_one real_one) (real_lt real_one tpei_hi_one).
Proof.
  exact (@uahlc_lo_lt_one_hi_one tpei_expf tpei_expf_zero
           tpei_expf_mono_lt).
Defined.

Theorem tpei_uahlc_omd_bounded_one :
  And (real_lt real_zero (real_plus real_one (real_opp (real_mult tpei_lo_one tpei_lo_one))))
      (real_lt (real_plus real_one (real_opp (real_mult tpei_lo_one tpei_lo_one)))
               real_one).
Proof.
  exact (@uahlc_omd_bounded_one tpei_lpc tpei_expf
           tpei_expf_pos tpei_expf_zero tpei_expf_mono_lt).
Defined.

Theorem tpei_uahlc_lo_one_hi_full :
  And (real_lt tpei_lo_one real_one)
      (And (real_lt real_one tpei_hi_one) (real_lt tpei_lo_one tpei_hi_one)).
Proof.
  exact (@uahlc_lo_one_hi_full tpei_expf tpei_expf_zero
           tpei_expf_mono_lt).
Defined.

(* Closing block: one assumption audit per theorem, in the style of the     *)
(* upstream hosts; every line reports closed under the global context. *)
Print Assumptions tpei_p7a_lo_lt_one_req.
Print Assumptions tpei_p7d_hi_gt_one_req.
Print Assumptions tpei_uahl_lo_lt_one_hi.
Print Assumptions tpei_uahl_lo_lt_hi.
Print Assumptions tpei_uahl_delta_star_bounded.
Print Assumptions tpei_uahl_omd_bounded.
Print Assumptions tpei_uahl_omd_bounded_one.
Print Assumptions tpei_uahl_lo_lt_hi_one.
Print Assumptions tpei_uahlc_lo_lt_one_hi_one.
Print Assumptions tpei_uahlc_omd_bounded_one.
Print Assumptions tpei_uahlc_lo_one_hi_full.
