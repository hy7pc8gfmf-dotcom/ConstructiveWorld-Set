(* ===================================================================== *)
(* Module   : planb4_calib_chain_host_n9                                 *)
(* Mission.   Verify at index n = 9 that the integer numerators of the   *)
(*   assembled rational channel values planb4_abqA 9 and planb4_abqB 9   *)
(*   match the tabulated calibration integers planb3_g1_A 9 and          *)
(*   planb3_g1_B 9, carried on the Set-level equality carrier zzId over  *)
(*   the decidable boolean predicate Z.eqb. Each proof transports along  *)
(*   the imported chain-tail literal certificate pb4cwin_abqXeq_n9 and   *)
(*   closes with one concrete integer comparison, avoiding re-evaluation *)
(*   of the Laurent expansion and fold.                                  *)
(* Dependencies. zzm1_gauss (zzId); planb4_g1_ab_def (planb4_abqA,       *)
(*   planb4_abqB); planb3_g1_calib (planb3_g1_A, planb3_g1_B);           *)
(*   planb4_calib_chain_build_n9 (pb4cwin_abqAeq_n9, pb4cwin_abqBeq_n9,  *)
(*   pb4cwin_litA_n9, pb4cwin_litB_n9, pb4cwin_idR_bool,                 *)
(*   pb4cwin_trans_bool, pb4cwin_cong_Q_bool); Stdlib QArith.QArith,     *)
(*   ZArith.ZArith.                                                      *)
(* References. planb4_g1_ab_def.v:60-67 (rational channel assemblies);   *)
(*   planb3_g1_calib.v:36,83 (tabulated calibration sequences);          *)
(*   planb4_calib_chain_build_n9.v:286-331 (index-9 literal identities). *)
(* Constructivity. Both statements live strictly in Set on the zzId      *)
(*   carrier over the decidable predicate Z.eqb: zero Prop statements,   *)
(*   zero Prop premises, zero Prop components; only monomorphic Q/bool   *)
(*   identity combinators are used; both theorems close transparently    *)
(*   with Defined (no opaque Qed bridges); vm_compute is confined to the *)
(*   two closed concrete-integer pins; axiom-free (audited below).       *)
(* Build. rocq c -native-compiler no -q -Q <library root> ""             *)
(*   planb4_calib_chain_host_n9.v (Rocq 9.3.0).                          *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith ZArith.ZArith.
Require Import zzm1_gauss.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_build_n9.

(* ===================================================================== *)
(* Section 1: index-9 calibration anchors on the Set-level carrier.      *)
(* ===================================================================== *)

(* A-channel anchor: the assembled numerator matches the tabulated row. *)
Example pb4cwin_ab_Acal_n9 :
  zzId (Z.eqb (Qnum (planb4_abqA 9)) (planb3_g1_A 9)) true.
Proof.
  assert (Hval : zzId (Z.eqb (Qnum (inject_Z pb4cwin_litA_n9)) (planb3_g1_A 9)) true).
  { vm_compute. exact (pb4cwin_idR_bool true). }
  exact (pb4cwin_trans_bool _ _ _
    (pb4cwin_cong_Q_bool (fun q => Z.eqb (Qnum q) (planb3_g1_A 9)) _ _ pb4cwin_abqAeq_n9)
    Hval).
Defined.

(* B-channel anchor: the companion channel matches the tabulated row. *)
Example pb4cwin_ab_Bcal_n9 :
  zzId (Z.eqb (Qnum (planb4_abqB 9)) (planb3_g1_B 9)) true.
Proof.
  assert (Hval : zzId (Z.eqb (Qnum (inject_Z pb4cwin_litB_n9)) (planb3_g1_B 9)) true).
  { vm_compute. exact (pb4cwin_idR_bool true). }
  exact (pb4cwin_trans_bool _ _ _
    (pb4cwin_cong_Q_bool (fun q => Z.eqb (Qnum q) (planb3_g1_B 9)) _ _ pb4cwin_abqBeq_n9)
    Hval).
Defined.

(* ===================================================================== *)
(* Section 2: assumption audit (one line per theorem of this module).    *)
(* ===================================================================== *)

Print Assumptions pb4cwin_ab_Acal_n9.
Print Assumptions pb4cwin_ab_Bcal_n9.
