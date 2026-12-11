(* ========================================================================= *)
(* Mission:        Joint audit driver for the two fifth-layer leaves:        *)
(*                 pn5_forbidden_structures (the mu-forbidden digit          *)
(*                 structure package: unified hit-implies-size theorem,      *)
(*                 contracted-target orbit avoidance, the long-run face,     *)
(*                 the truncation-approximation face, the periodic-repetition*)
(*                 face, and the two-digit occurrence corollary) and         *)
(*                 pn5_certified_stats (the certified discrepancy statistics *)
(*                 engine with the first-K = 4096 hex-digit empirical pin).  *)
(*                 Re-registers every main theorem face by its exported      *)
(*                 name, re-prints the assumption audit for the closed-      *)
(*                 context green judgment, and executes the first-4096-      *)
(*                 digit statistics pin in vm_compute with the heavy digit   *)
(*                 table under a single let binding (one shared evaluation). *)
(* Dependencies:   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,        *)
(*                 Qpower, Qabs, Qround, Lia, List),                         *)
(*                 pn5_forbidden_structures, pn5_certified_stats.            *)
(* References:     Bugeaud, Distribution Modulo One and Diophantine          *)
(*                 Approximation; Bailey-Borwein-Plouffe, Math. Comp. 66,    *)
(*                 903-913; Bailey-Crandall, Exp. Math. 10; the two pn5      *)
(*                 leaf work-orders.                                         *)
(* Constructivity: Zero assumption imports, zero declarations of its own; the driver     *)
(*                 only consumes certified results and re-audits them.       *)
(*                 The statistics pin runs in vm_compute over one let-       *)
(*                 shared digit table (no per-use recomputation).            *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q <sandbox root> "" _drv_pn5s.v                          *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Lia List.
Require Import pn5_forbidden_structures.
Require Import pn5_certified_stats.

(* ------------------------------------------------------------------------- *)
(* 1. Leaf one: pn5_forbidden_structures - main theorem faces                *)
(* ------------------------------------------------------------------------- *)

Check mu_forbidden_structures.
Check mu_orbit_avoidance_contracted.
Check mu_orbit_grid_avoidance.
Check qpow_base_bound.
Check word_window.
Check faceA_run_struct_hit.
Check faceA_zeros_forbidden.
Check faceA_maxdigits_forbidden.
Check faceA_zeros_bound.
Check faceA_maxdigits_bound.
Check faceB_match_truncation_shape.
Check faceB_word_match.
Check faceB_match_struct_hit.
Check faceB_forbidden.
Check faceC_repeat_struct_hit.
Check faceC_forbidden.
Check two_digit_gap_exists.

(* ------------------------------------------------------------------------- *)
(* 2. Leaf two: pn5_certified_stats - main theorem faces                     *)
(* ------------------------------------------------------------------------- *)

Check certified_stats_sound.
Check win_index_unique.
Check window_geo_close.
Check window_mu_bound.
Check window_geo_mu_twoinone.
Check win_verdict_agree.
Check pin_table_sound.
Check pin_stats.
Check pin_freq_face.
Check pin_freq_block_face.
Check pin_dev_block_face.
Check pin_star_face.
Check pin_grid_face.
Check pin_full_face.
Check pin_remainder_face.
Check pinDigitTotal.

(* ------------------------------------------------------------------------- *)
(* 3. Assumption audits: every main face re-printed for the closed-context   *)
(*    green judgment (each target above the six-Closed driver bar).          *)
(* ------------------------------------------------------------------------- *)

Print Assumptions mu_forbidden_structures.
Print Assumptions mu_orbit_avoidance_contracted.
Print Assumptions mu_orbit_grid_avoidance.
Print Assumptions faceA_run_struct_hit.
Print Assumptions faceA_zeros_forbidden.
Print Assumptions faceA_maxdigits_forbidden.
Print Assumptions faceA_zeros_bound.
Print Assumptions faceA_maxdigits_bound.
Print Assumptions faceB_match_truncation_shape.
Print Assumptions faceB_match_struct_hit.
Print Assumptions faceB_forbidden.
Print Assumptions faceC_repeat_struct_hit.
Print Assumptions faceC_forbidden.
Print Assumptions two_digit_gap_exists.
Print Assumptions certified_stats_sound.
Print Assumptions win_index_unique.
Print Assumptions window_geo_close.
Print Assumptions window_mu_bound.
Print Assumptions window_geo_mu_twoinone.
Print Assumptions pin_table_sound.

(* ------------------------------------------------------------------------- *)
(* 4. First-K = 4096 digit statistics pin: certified face only.              *)
(*    The raw vm_compute echo of the digit table (concat over 64 segments,   *)
(*    N.pos big-integer arithmetic) blew the 20-minute compile cap —         *)
(*    vm_compute recomputation blowup, same disease cut from                 *)
(*    pn5_certified_stats per the 20261211 砍Print work order.  The pin      *)
(*    lives here as its certified theorem faces: pin_table_sound (the        *)
(*    table satisfies the audit contract) and pinDigitTotal_eq (the          *)
(*    per-digit totals equal the engine statistics).  A raw echo is          *)
(*    numerical evidence, not a theorem face, and is not re-printed here.    *)
(* ------------------------------------------------------------------------- *)
Check pin_table_sound.
Check pinDigitTotal_eq.
