(* ===================================================================== *)
(* Module   : planb4_calib_chain_host_n30                                 *)
(* Mission. two calibration anchors at the window point n = 30: the     *)
(*            assembled A-channel and B-channel rational values          *)
(*            planb4_abqA 30 / planb4_abqB 30 (sums over the Laurent     *)
(*            pole data) land exactly on the frozen integer calibration  *)
(*            table rows planb3_g1_A 30 / planb3_g1_B 30, read out as    *)
(*            decidable boolean equalities Z.eqb (Qnum ...) ... = true.  *)
(*            Each proof transports the chain-tail identity certificate  *)
(*            pb4cwin_abqXeq_n30 (assembled rational = table literal)    *)
(*            and closes with one integer comparison, so no anchor here  *)
(*            re-runs the Laurent chain or the fold.                     *)
(* Dependencies. planb4_g1_ab_def (planb4_abqA/planb4_abqB);             *)
(*            planb3_g1_calib (frozen tables planb3_g1_A/planb3_g1_B);   *)
(*            planb4_calib_chain_glue_qred (pb4cwin_zzId_eq);            *)
(*            planb4_calib_chain_build_n30 (pb4cwin_abqAeq_n30,          *)
(*            pb4cwin_abqBeq_n30); zzm1_gauss (zzId carrier); Stdlib     *)
(*            QArith.QArith/QArith.Qcanon/ZArith.ZArith/List.            *)
(* References. planb4_g1_ab_def.v:157-181 (the anchor block this twins); *)
(*            zzm1_gauss.v:43-44 (zzId, single-constructor Set identity);*)
(*            planb4_calib_chain_glue_qred.v:29 (pb4cwin_zzId_eq).       *)
(* Constructivity. both statement faces are decidable boolean-equality   *)
(*            forms (Z.eqb ... = true): no Prop-valued predicate appears *)
(*            in any statement, and the Set-level zzId certificates      *)
(*            enter proof bodies only. Both anchors close Defined;       *)
(*            vm_compute only at the concrete n = 30 pins; zero axioms,  *)
(*            admits, classical logic.                                   *)
(* Build. rocq c -native-compiler no -q -Q <Set-world Live dir> "" this  *)
(*            file (single shot; products stay in the sandbox).          *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith QArith.Qcanon ZArith.ZArith List.
Require Import zzm1_gauss.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.
Require Import planb4_calib_chain_glue_qred.
Require Import planb4_calib_chain_build_n30.

(* A-channel anchor: the assembled value lands on the frozen table row. *)
Example pb4cwin_ab_Acal_n30 :
  Z.eqb (Qnum (planb4_abqA 30)) (planb3_g1_A 30) = true.
Proof.
  rewrite (pb4cwin_zzId_eq pb4cwin_abqAeq_n30).
  vm_compute. reflexivity.
Defined.

(* B-channel anchor: the s-channel twin. *)
Example pb4cwin_ab_Bcal_n30 :
  Z.eqb (Qnum (planb4_abqB 30)) (planb3_g1_B 30) = true.
Proof.
  rewrite (pb4cwin_zzId_eq pb4cwin_abqBeq_n30).
  vm_compute. reflexivity.
Defined.

(* ============================================================ *)
(* Assumption audit: one line per theorem.                       *)
(* ============================================================ *)

Print Assumptions pb4cwin_ab_Acal_n30.
Print Assumptions pb4cwin_ab_Bcal_n30.
