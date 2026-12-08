(* ========================================================================= *)
(* _drv_pn3.v                                                                *)
(* Mission:        Joint driver for the four pn3 leaves: the arctan-series,  *)
(*                 BBP-formula, Bailey-Crandall conditional-normality and    *)
(*                 hex digit-extractor faces.  It Checks the main theorem    *)
(*                 signatures (bbp_identity; HypothesisA with hypA_unif and  *)
(*                 bbp16_pending__normal16 over the open registered face     *)
(*                 bbp16_pending_face; hexDigitAt with its window            *)
(*                 correctness faces and the first twelve pinned digits),    *)
(*                 Prints the assumption audit of the proven main theorems,  *)
(*                 and re-runs Separate Extraction of hexDigitAt so the      *)
(*                 Obj.magic scan stays part of the standard build.          *)
(* Dependencies:   C0_SetOrderQ, pn3_atan_series, pn3_bbp_formula,          *)
(*                 pn3_bailey_crandall, pn3_hex_extractor; Stdlib           *)
(*                 extraction plugin for the Separate Extraction command.   *)
(* References:     Bailey-Borwein-Plouffe, Math. Comp. 66 (1997), 903-913;  *)
(*                 Bailey-Crandall, Experimental Math. 10 (2001), 191-206   *)
(*                 (Hypothesis A, Theorem 1); Machin (1706).                 *)
(* Constructivity: Every audited theorem is expected to print verdict        *)
(*                 Closed under the global context; the audit set covers     *)
(*                 eighteen proven statements over the arctan-series,        *)
(*                 BBP-formula and extractor leaves, each verified Closed    *)
(*                 in its own leaf.  Bailey-Crandall statements are          *)
(*                 registered by signature Check only: HypothesisA is a      *)
(*                 record definition; bbp16_pending__normal16 packages its   *)
(*                 two BBP premises, undischarged, in bbp16_pending_face.    *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                   -Q <sandbox root> "" _drv_pn3.v; Separate Extraction    *)
(*                 hexDigitAt; scan the produced .ml for Obj.magic (zero).   *)
(* ========================================================================= *)

Require Import C0_SetOrderQ pn3_atan_series pn3_bbp_formula
               pn3_bailey_crandall pn3_hex_extractor.
From Stdlib Require Import Extraction.

(* --- Main theorem signatures -------------------------------------------- *)

Check bbp_identity.
Check HypothesisA.
Check hypA_unif.
Check bbp16_pending_face.
Check bbp16_pending__normal16.
Check hypothesisA_bbp_pi__normal16.
Check unif_word_freq.
Check hypA_orbit_bounds.

(* --- Extractor correctness signatures ----------------------------------- *)

Check hexDigitAt.
Check hexDigitAt_window.
Check hexDigitAt_decision_window.
Check hexDigitAt_unique_window.

(* --- First twelve pinned digits ------------------------------------------ *)

Check hexDigitAt_1.
Check hexDigitAt_2.
Check hexDigitAt_3.
Check hexDigitAt_4.
Check hexDigitAt_5.
Check hexDigitAt_6.
Check hexDigitAt_7.
Check hexDigitAt_8.
Check hexDigitAt_9.
Check hexDigitAt_10.
Check hexDigitAt_11.
Check hexDigitAt_12.

(* --- Assumption audit: expected verdict for each entry is the literal    *)
(* --- line Closed under the global context.                                *)

Print Assumptions atan_remainder.
Print Assumptions merge_coeff_id.
Print Assumptions merge_part_id.
Print Assumptions pi4_squeeze.
Print Assumptions pi4_bracket.
Print Assumptions pi_squeeze.
Print Assumptions pi_bracket.
Print Assumptions bbp_S_tail.
Print Assumptions bbp_S_tail_harm.
Print Assumptions bbp_identity.
Print Assumptions bbp_half_face_id.
Print Assumptions bbp_pi4_conditional_agreement.
Print Assumptions hexDividend_nonneg.
Print Assumptions hexDivisor_pos.
Print Assumptions hexDigitAt_window.
Print Assumptions hexDigitAt_unique_window.
Print Assumptions hexDigitAt_1.
Print Assumptions hexDigitAt_12.

(* --- Separate Extraction of the digit decision --------------------------- *)

Separate Extraction hexDigitAt.
