(* ========================================================================== *)
(* Module   : abl_tail_expf_iface_inst                                        *)
(* Mission. Instance block for a strictly monotone positive exponential      *)
(*            family expf on the constructive real line (the Cauchy-         *)
(*            sequence carrier Real): the carrier function tpei_expf with    *)
(*            its five field slots, unit temperature/spread world data,      *)
(*            two abstract-expf order mirrors, and nine LoHi bounds          *)
(*            lo < 1 < hi, lo < hi, 0 < lo^2 < 1, 0 < 1 - lo^2 < 1           *)
(*            at that instance and at unit temperature/spread.               *)
(* Dependencies. S01_BaseRing (And, the Set product); S02_CauchyComplete     *)
(*            (Real, real_lt/real_le/real_eq, real_eq_sym/trans,            *)
(*            real_mult_comm/zero); S03_QExp (real_inv_pos,                 *)
(*            real_inv_pos_pos); S07_RealSetoidExpLog                       *)
(*            (RealSetoid.real_lt_id_l/r, real_mult_lt_compat,               *)
(*            real_lt_zero_opp, real_lt_zero_one, real_mult_positive,        *)
(*            real_lt_plus_compat_lt_le); UpAblD1_expf_pack (uabd1x slots);  *)
(*            UpReqConcFin2 (cf2_temp/cf2_Delta); the two LoHi bound files.  *)
(* References. Host sections UahlPair/UahlStar/UahlSbInst of                 *)
(*            ToyR_UpAblP7_LoHiSqueeze and UahlCross of                      *)
(*            ToyR_UpAblP7_LoHiCross: their exports bind every interface     *)
(*            field at its concrete real_* value on the fixed carrier Real;  *)
(*            the applications below supply the data arguments only.         *)
(* Constructivity. All statement faces carried by Set: order faces are       *)
(*            real_lt/real_eq (built over QltT on Q), conjunctions the       *)
(*            Set product And; zero Prop statements, zero axioms, zero       *)
(*            admits; proof bodies are pure instantiation and equational     *)
(*            chains; Qed marks opaque proof objects of Set-carried          *)
(*            statements only.                                               *)
(* Build. rocq c -native-compiler no -q -Q <tree root> "" abl_tail_expf_iface_inst.v *)
(* ========================================================================== *)
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
Require Import UpAblD1_expf_pack.
Require Import UpReqConcFin2.
Require Import ToyR_UpAblP7_LoHiSqueeze.
Require Import ToyR_UpAblP7_LoHiCross.

(* ============================================================ *)
(* Part 0: two order mirrors for an abstract positive exponential  *)
(*   family over the concrete carrier; expf stays a universally    *)
(*   quantified map, every interface field is consumed at its      *)
(*   concrete real_* value.                                        *)
(* ============================================================ *)

(* Mirror 1: given Delta > 0, expf(0) = 1, strict monotonicity and
   invT > 0, the low value expf(invT * (-Delta)) lies below one. *)
Theorem tpei_p7a_lo_lt_one_req :
  forall (Delta : Real) (Delta_pos : real_lt real_zero Delta)
         (expf : Real -> Real)
         (expf_zero : real_eq (expf real_zero) real_one)
         (expf_mono_lt : forall a b : Real, real_lt a b -> real_lt (expf a) (expf b))
         (invT : Real),
  real_lt real_zero invT ->
  real_lt (expf (real_mult invT (real_opp Delta))) real_one.
Proof.
  intros Delta Delta_pos expf expf_zero expf_mono_lt invT Hin.
  assert (Hond := real_lt_zero_opp Delta Delta_pos).
  assert (Hm : real_lt (real_mult (real_opp Delta) invT) real_zero).
  { apply (RealSetoid.real_lt_id_r (real_mult (real_opp Delta) invT)
             (real_mult real_zero invT) real_zero
             (real_eq_trans (real_mult real_zero invT)
                (real_mult invT real_zero) real_zero
                (real_mult_comm real_zero invT) (real_mult_zero invT))).
    exact (real_mult_lt_compat (real_opp Delta) real_zero invT Hond Hin). }
  apply (RealSetoid.real_lt_id_r (expf (real_mult invT (real_opp Delta)))
           (expf real_zero) real_one expf_zero).
  apply (expf_mono_lt (real_mult invT (real_opp Delta)) real_zero).
  apply (RealSetoid.real_lt_id_l (real_mult invT (real_opp Delta))
           (real_mult (real_opp Delta) invT) real_zero
           (real_mult_comm invT (real_opp Delta))).
  exact Hm.
Qed.

(* Mirror 2: given temp > 0, Delta > 0, expf positive, expf(0) = 1 and
   strict monotonicity, the high value expf(inv(temp) * Delta) lies
   above one. *)
Theorem tpei_p7d_hi_gt_one_req :
  forall (temp : Real) (temp_pos : real_lt real_zero temp)
         (Delta : Real) (Delta_pos : real_lt real_zero Delta)
         (expf : Real -> Real)
         (expf_pos : forall x : Real, real_lt real_zero (expf x))
         (expf_zero : real_eq (expf real_zero) real_one)
         (expf_mono_lt : forall a b : Real, real_lt a b -> real_lt (expf a) (expf b)),
  real_lt real_one (expf (real_mult (real_inv_pos temp temp_pos) Delta)).
Proof.
  intros temp temp_pos Delta Delta_pos expf expf_pos expf_zero expf_mono_lt.
  exact (RealSetoid.real_lt_id_l real_one (expf real_zero)
           (expf (real_mult (real_inv_pos temp temp_pos) Delta))
           (real_eq_sym (expf real_zero) real_one expf_zero)
           (expf_mono_lt real_zero (real_mult (real_inv_pos temp temp_pos) Delta)
              (real_mult_positive (real_inv_pos temp temp_pos) Delta
                 (real_inv_pos_pos temp temp_pos) Delta_pos))).
Qed.

(* ============================================================ *)
(* Part A: the named six-piece exponential-family bank, each slot  *)
(*   a transparent Definition consuming the uabd1x supply          *)
(*   verbatim; plus the unconditional strict-order additivity      *)
(*   supply piece.                                                 *)
(* ============================================================ *)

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

Definition tpei_lpc :
  forall a b c d : Real,
    real_lt a b -> real_le c d -> real_lt (real_plus a c) (real_plus b d)
  := real_lt_plus_compat_lt_le.

(* ============================================================ *)
(* Part B: unit temperature and unit spread world data.            *)
(* ============================================================ *)

Definition tpei_temp : Real := cf2_temp.

Definition tpei_temp_pos : real_lt real_zero tpei_temp := cf2_temp_pos.

Definition tpei_Delta : Real := cf2_Delta.

Definition tpei_Delta_pos : real_lt real_zero tpei_Delta := cf2_Delta_pos.

(* ============================================================ *)
(* Part C: the nine LoHi bounds at the named instance and at the   *)
(*   unit instance; lo/hi abbreviations kept as transparent        *)
(*   Definitions so the statement faces stay readable.             *)
(* ============================================================ *)

Definition tpei_invT : Real := real_inv_pos tpei_temp tpei_temp_pos.

Definition tpei_lo : Real :=
  tpei_expf (real_mult tpei_invT (real_opp tpei_Delta)).

Definition tpei_hi : Real := tpei_expf (real_mult tpei_invT tpei_Delta).

Definition tpei_invT_one : Real := real_inv_pos real_one real_lt_zero_one.

Definition tpei_lo_one : Real :=
  tpei_expf (real_mult tpei_invT_one (real_opp real_one)).

Definition tpei_hi_one : Real := tpei_expf (real_mult tpei_invT_one real_one).

(* --- squeeze family: six bounds --- *)

Theorem tpei_uahl_lo_lt_one_hi :
  And (real_lt tpei_lo real_one) (real_lt real_one tpei_hi).
Proof.
  exact (@uahl_lo_lt_one_hi tpei_temp tpei_temp_pos
           tpei_Delta tpei_Delta_pos tpei_expf tpei_expf_zero
           tpei_expf_mono_lt).
Qed.

Theorem tpei_uahl_lo_lt_hi : real_lt tpei_lo tpei_hi.
Proof.
  exact (@uahl_lo_lt_hi tpei_temp tpei_temp_pos
           tpei_Delta tpei_Delta_pos tpei_expf tpei_expf_zero
           tpei_expf_mono_lt).
Qed.

Theorem tpei_uahl_delta_star_bounded :
  And (real_lt real_zero (real_mult tpei_lo tpei_lo))
      (real_lt (real_mult tpei_lo tpei_lo) real_one).
Proof.
  exact (@uahl_delta_star_bounded tpei_temp tpei_temp_pos
           tpei_Delta tpei_Delta_pos tpei_expf tpei_expf_pos
           tpei_expf_zero tpei_expf_mono_lt).
Qed.

Theorem tpei_uahl_omd_bounded :
  And (real_lt real_zero (real_plus real_one (real_opp (real_mult tpei_lo tpei_lo))))
      (real_lt (real_plus real_one (real_opp (real_mult tpei_lo tpei_lo))) real_one).
Proof.
  exact (@uahl_omd_bounded tpei_lpc tpei_temp tpei_temp_pos
           tpei_Delta tpei_Delta_pos tpei_expf tpei_expf_pos
           tpei_expf_zero tpei_expf_mono_lt).
Qed.

Theorem tpei_uahl_omd_bounded_one :
  And (real_lt real_zero (real_plus real_one (real_opp (real_mult tpei_lo_one tpei_lo_one))))
      (real_lt (real_plus real_one (real_opp (real_mult tpei_lo_one tpei_lo_one)))
               real_one).
Proof.
  exact (@uahl_omd_bounded_one tpei_lpc tpei_expf
           tpei_expf_pos tpei_expf_zero tpei_expf_mono_lt).
Qed.

Theorem tpei_uahl_lo_lt_hi_one : real_lt tpei_lo_one tpei_hi_one.
Proof.
  exact (@uahl_lo_lt_hi_one tpei_expf tpei_expf_zero
           tpei_expf_mono_lt).
Qed.

(* --- crossing family: three bounds at the unit instance --- *)

Theorem tpei_uahlc_lo_lt_one_hi_one :
  And (real_lt tpei_lo_one real_one) (real_lt real_one tpei_hi_one).
Proof.
  exact (@uahlc_lo_lt_one_hi_one tpei_expf tpei_expf_zero
           tpei_expf_mono_lt).
Qed.

Theorem tpei_uahlc_omd_bounded_one :
  And (real_lt real_zero (real_plus real_one (real_opp (real_mult tpei_lo_one tpei_lo_one))))
      (real_lt (real_plus real_one (real_opp (real_mult tpei_lo_one tpei_lo_one)))
               real_one).
Proof.
  exact (@uahlc_omd_bounded_one tpei_lpc tpei_expf
           tpei_expf_pos tpei_expf_zero tpei_expf_mono_lt).
Qed.

Theorem tpei_uahlc_lo_one_hi_full :
  And (real_lt tpei_lo_one real_one)
      (And (real_lt real_one tpei_hi_one) (real_lt tpei_lo_one tpei_hi_one)).
Proof.
  exact (@uahlc_lo_one_hi_full tpei_expf tpei_expf_zero
           tpei_expf_mono_lt).
Qed.

(* ---- closing audit: one Print Assumptions per statement ---- *)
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
