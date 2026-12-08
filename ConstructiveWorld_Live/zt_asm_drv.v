(* ========================================================================= *)
(* zt_asm_drv.v                                                              *)
(* Ticket no.:     ZT-HANDOVER seat zt-assembly-cast (SHARED        *)
(*                 section 2 row 42, phase 2 seat 3).                        *)
(* Mission.        Joint driver for the assembly bridge build: it Checks the *)
(*                 bridge statement signatures (asm_unifface_H1_H2__normal16,*)
(*                 asm_orbit_H1_H2__normal16, asm_pibind_matched_conditional,*)
(*                 and the witness pins), re-audits the assumption face of   *)
(*                 the consumed certified chain, and re-runs Separate        *)
(*                 Extraction of the witness carriers so the Obj.magic scan  *)
(*                 stays part of the standard build.                         *)
(* Dependencies.   C0_SetOrderQ, C0_DigitStream, C0_EquidistNormal,          *)
(*                 pn3_atan_series, pn3_bbp_formula, pn3_bailey_crandall,    *)
(*                 zt_asm_bridge; Stdlib Extraction.                         *)
(* Statement faces: signature Checks and assumption audit only; the proven   *)
(*                 statements live in zt_asm_bridge.v and the certified      *)
(*                 pn3 leaves.                                               *)
(* Source routing: zt_asm_bridge (this build) + C0_SetOrderQ + C0_DigitStream*)
(*                 + C0_EquidistNormal + pn3_atan_series + pn3_bbp_formula   *)
(*                 + pn3_bailey_crandall (certified copies under this build  *)
(*                 directory; sandbox originals untouched).                  *)
(* References.     Bailey-Borwein-Plouffe, Math. Comp. 66 (1997), 903-913;   *)
(*                 Bailey-Crandall, Experimental Math. 10 (2001), 191-206.   *)
(* Constructivity. Every audited statement is expected to print verdict      *)
(*                 Closed under the global context.                          *)
(* Build.          python3 -I scripts/zt-assembly-cast_build.py              *)
(* ========================================================================= *)

Require Import C0_SetOrderQ C0_DigitStream C0_EquidistNormal
               pn3_atan_series pn3_bbp_formula pn3_bailey_crandall
               zt_asm_bridge.
From Stdlib Require Import Extraction.

(* --- Bridge statement signatures ---------------------------------------- *)

Check asm_unifface_H1_H2__normal16.
Check asm_orbit_H1_H2__normal16.
Check asm_pibind_matched_conditional.

(* --- Consumed certified chain signatures -------------------------------- *)

Check bbp16_pending_face.
Check bbp16_pending__normal16.
Check hypA_normal_modulus.
Check unif_word_freq.
Check hypothesisA_bbp_pi__normal16.
Check IsNormal_base16.
Check bbp_identity.
Check bbp_pi4_conditional_agreement.

(* --- Witness pin signatures ---------------------------------------------- *)

Check wgap25.
Check wbind_bound25.
Check wrow_heads.
Check wrow_bind_faces.
Check wbbp_B25_pin.
Check wpi_part25_pin.
Check wgap25_pin.
Check wgap25_le_bound_pin.
Check wwidth_contract_pin.

(* --- Assumption audit: expected verdict for every entry is the literal   *)
(* --- line Closed under the global context.                                *)

Print Assumptions asm_unifface_H1_H2__normal16.
Print Assumptions asm_orbit_H1_H2__normal16.
Print Assumptions asm_pibind_matched_conditional.
Print Assumptions wbbp_B25_pin.
Print Assumptions wpi_part25_pin.
Print Assumptions wgap25_pin.
Print Assumptions wgap25_le_bound_pin.
Print Assumptions wwidth_contract_pin.
Print Assumptions bbp16_pending__normal16.
Print Assumptions hypA_normal_modulus.
Print Assumptions unif_word_freq.
Print Assumptions hypA_unif.
Print Assumptions hypothesisA_bbp_pi__normal16.
Print Assumptions bbp_pi4_conditional_agreement.
Print Assumptions bbp_identity.

(* --- Separate Extraction of the witness carriers ------------------------- *)

Separate Extraction wgap25 wbind_bound25 wrow_heads wrow_bind_faces.
