(* ===================================================================== *)
(* Module   : planb4_calib_chain_host_n18                                *)
(* Mission. The two integer-part calibration anchors at n = 18: each     *)
(*   anchor certifies, on the Set-level zzId equality carrier, that      *)
(*   Z.eqb (Qnum (planb4_abqA 18)) (planb3_g1_A 18) (and the s-channel   *)
(*   twin on planb4_abqB / planb3_g1_B) evaluates to true.  Both close   *)
(*   from the chain-tail certificates pb4cwin_abqAeq_n18 /               *)
(*   pb4cwin_abqBeq_n18, which pin planb4_abqA 18 / planb4_abqB 18 to    *)
(*   frozen integer literals, plus one concrete integer comparison; no   *)
(*   anchor re-triggers the Laurent pole chain or the window fold.       *)
(* Dependencies. zzm1_gauss (zzId, zzId_from_eq); planb4_g1_ab_def       *)
(*   (planb4_abqA, planb4_abqB); planb3_g1_calib (planb3_g1_A,           *)
(*   planb3_g1_B); planb4_calib_chain_build_n18 (pb4cwin_abqAeq_n18,     *)
(*   pb4cwin_abqBeq_n18); Stdlib QArith/ZArith.                          *)
(* References. planb4_g1_ab_def (the anchor block carrying abqA/abqB     *)
(*   integer-part pins); planb4_calib_chain_build_n18 (the chain-tail    *)
(*   literal certificates); planb4_calib_chain_glue_qred (the zzId       *)
(*   carrier conventions, Leibniz projection assembled at use sites).    *)
(* Constructivity. Statement faces are Set-borne on the zzId carrier:    *)
(*   zero Prop statements, zero embedded Prop components.  Each proof is *)
(*   one carrier-borne rewrite (the Leibniz projection of the imported   *)
(*   certificate, assembled by matching the carrier) plus one concrete-  *)
(*   integer vm_compute pin.  Both anchors end in Defined; no axioms, no *)
(*   admits, no Qed.                                                     *)
(* Build. rocq c -native-compiler no -q -Q <module tree root> ""         *)
(*   planb4_calib_chain_host_n18.v (Rocq 9.3; products stay beside this  *)
(*   file; the module tree is read-only).                                *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith ZArith.ZArith.
Require Import zzm1_gauss.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_build_n18.

(* A-channel anchor: the integer part of planb4_abqA at n = 18 equals the
   frozen calibration table entry planb3_g1_A 18. *)
Theorem pb4cwin_ab_Acal_n18 :
  zzId (Z.eqb (Qnum (planb4_abqA 18)) (planb3_g1_A 18)) true.
Proof.
  apply zzId_from_eq.
  pose proof (match pb4cwin_abqAeq_n18 in zzId _ y'
                return planb4_abqA 18 = y' with
              | zzIdR => eq_refl end) as HA.
  rewrite HA.
  vm_compute. reflexivity.
Defined.

(* B-channel anchor: the s-channel twin. *)
Theorem pb4cwin_ab_Bcal_n18 :
  zzId (Z.eqb (Qnum (planb4_abqB 18)) (planb3_g1_B 18)) true.
Proof.
  apply zzId_from_eq.
  pose proof (match pb4cwin_abqBeq_n18 in zzId _ y'
                return planb4_abqB 18 = y' with
              | zzIdR => eq_refl end) as HB.
  rewrite HB.
  vm_compute. reflexivity.
Defined.

(* ============================================================= *)
(* Assumption audit                                              *)
(* ============================================================= *)

Print Assumptions pb4cwin_ab_Acal_n18.
Print Assumptions pb4cwin_ab_Bcal_n18.
