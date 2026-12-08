(* ========================================================================= *)
(* Mission:        Audit driver for the fifth-layer orbit-digit-stream       *)
(*                 bridge leaf.  Re-registers the main theorem faces by      *)
(*                 their exported names, with the work-order face names      *)
(*                 mapped onto them:                                         *)
(*                   work-order "orbit_digit_shift reading theorem"          *)
(*                     -> orbit_read_eq_win (exact identity), supplemented  *)
(*                        by orbit_window_identity (the err bracket pair    *)
(*                        with the explicit tail bound b^(-K) * 17/15);     *)
(*                   work-order "orbit_equidist <-> normal bridge"          *)
(*                     -> normal16_pi_iff_equidist16_pi, supplemented by    *)
(*                        the two directional theorems;                     *)
(*                   work-order "modulus transfer"                          *)
(*                     -> bfm_to_modulus16 (explicit if-modulus) and        *)
(*                        bfm_to_threshold16 (threshold face transfer).     *)
(*                 Re-prints the assumption audit for the closed-context    *)
(*                 green judgment.                                          *)
(* Dependencies:   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,        *)
(*                 Qpower, Qabs, Qround, Lia), pn5_orbit_bridge.             *)
(* References:     Weyl equidistribution; Bailey-Crandall orbit hypothesis;  *)
(*                 the attack-surface registration of pn5_orbit_bridge.     *)
(* Constructivity: Zero assumption imports, zero declarations of its own; the driver     *)
(*                 only consumes certified results and re-audits them.       *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q <sandbox> "" _drv_pn5.v                                *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Lia.
Require Import pn5_orbit_bridge.

(* ------------------------------------------------------------------------- *)
(* 1. Work-Order Face One: orbit_digit_shift reading theorem                 *)
(*    (exported names: orbit_read_eq_win, orbit_window_identity)             *)
(* ------------------------------------------------------------------------- *)

Check orbit_read_eq_win.
Check orbit_window_identity.
Check dwin_lt1.

(* ------------------------------------------------------------------------- *)
(* 2. Work-Order Face Two: orbit_equidist <-> normal bridge                  *)
(*    (exported names: normal16_pi_iff_equidist16_pi plus the two            *)
(*     directional theorems)                                                 *)
(* ------------------------------------------------------------------------- *)

Check normal16_pi_iff_equidist16_pi.
Check normal16_pi_to_equidist16_pi.
Check equidist16_pi_to_normal16_pi.
Check bfm_to_oem.
Check oem_to_bfm.

(* ------------------------------------------------------------------------- *)
(* 3. Work-Order Face Three: modulus transfer                                *)
(*    (exported names: bfm_to_modulus16, bfm_to_threshold16)                 *)
(* ------------------------------------------------------------------------- *)

Check bfm_to_modulus16.
Check bfm_to_threshold16.

(* ------------------------------------------------------------------------- *)
(* 4. Bridge Support Faces (cylinder bridge, counting carriers, Pi stream)   *)
(* ------------------------------------------------------------------------- *)

Check dwin_cyl_block.
Check dwin_grid_lt.
Check count_lt_split.
Check block_count_cum.
Check block_count_sum_dev.
Check pi_hex_digits_range.

(* ------------------------------------------------------------------------- *)
(* 5. Phase-Window Transfer Faces (attack-surface registration)              *)
(* ------------------------------------------------------------------------- *)

Check orbit_phase_window_margin.
Check phase_fold_window_margin.

(* ------------------------------------------------------------------------- *)
(* 6. Assumption Audit                                                       *)
(* ------------------------------------------------------------------------- *)

Print Assumptions orbit_window_identity.
Print Assumptions orbit_read_eq_win.
Print Assumptions dwin_cyl_block.
Print Assumptions dwin_grid_lt.
Print Assumptions count_lt_split.
Print Assumptions block_count_cum.
Print Assumptions block_count_sum_dev.
Print Assumptions bfm_to_oem.
Print Assumptions oem_to_bfm.
Print Assumptions bfm_to_threshold16.
Print Assumptions bfm_to_modulus16.
Print Assumptions pi_hex_digits_range.
Print Assumptions normal16_pi_to_equidist16_pi.
Print Assumptions equidist16_pi_to_normal16_pi.
Print Assumptions normal16_pi_iff_equidist16_pi.
Print Assumptions orbit_phase_window_margin.
Print Assumptions phase_fold_window_margin.
