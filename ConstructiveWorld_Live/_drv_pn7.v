(* ========================================================================= *)
(* Mission:        Signature-check and premise-freedom audit driver for        *)
(*                 pn7_vacuum_map: the unified mu-hit structure theorem,     *)
(*                 the three structure instances (zero run, near-period      *)
(*                 repetition, self-copy), the explicit hit constant with    *)
(*                 its certificate, and the vacuum-band map face theorem.    *)
(* Dependencies:   Rocq Stdlib (Extraction-free audit driver),               *)
(*                 pn7_vacuum_map.                                           *)
(* References:     Bugeaud, Distribution Modulo One and Diophantine          *)
(*                 Approximation; the tau-power discretization discipline    *)
(*                 of the certified linear-form criterion.                   *)
(* Constructivity: Zero assumption imports expected on every audit (literal output       *)
(*                 Closed under the global context); all statements          *)
(*                 Set-carried through the local order carriers.             *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q . "" _drv_pn7.v                                        *)
(* ========================================================================= *)

Require Import pn7_vacuum_map.

(* ------------------------------------------------------------------------- *)
(* 1. Signature Checks                                                       *)
(* ------------------------------------------------------------------------- *)

Check pn7_powQ_inject.
Check pn7_powQ_add.
Check pn7_powQ_mono.
Check pn7_powQ_collapse.
Check pn7_Qpow_mono.
Check pn7_zdiv_mul.
Check pn7_zdivq_mul.
Check pn7_zdiv2_mul.
Check pn7_lt_split.
Check pn7_le_split.
Check pn7_ratio_lt.
Check hit_C.
Check pn7_hit_C_ge0.
Check pn7_hit_C_cert.
Check Hyp_sep.
Check dval_pos_face.
Check hit_theorem_general.
Check pn7_tail_const.
Check run_instance.
Check pn7_block_sum_spec.
Check period_instance.
Check selfcopy_instance.
Check pn7_forbid_line.
Check pn7_predict_ref.
Check vacuum_map_face.
Check pn7_face_forbid_hit.

(* ------------------------------------------------------------------------- *)
(* 2. Axiom-Freedom Audits                                                   *)
(* ------------------------------------------------------------------------- *)

Print Assumptions pn7_powQ_inject.
Print Assumptions pn7_powQ_add.
Print Assumptions pn7_powQ_mono.
Print Assumptions pn7_powQ_collapse.
Print Assumptions pn7_Qpow_mono.
Print Assumptions pn7_hit_C_cert.
Print Assumptions hit_theorem_general.
Print Assumptions run_instance.
Print Assumptions period_instance.
Print Assumptions selfcopy_instance.
Print Assumptions pn7_face_forbid_hit.
Print Assumptions pn7_block_sum_spec.
