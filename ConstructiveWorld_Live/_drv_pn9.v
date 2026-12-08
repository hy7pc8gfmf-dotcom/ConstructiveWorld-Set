(* ========================================================================= *)
(* Mission:        certification driver for the BBP live-vote anti-freeze    *)
(*                 core leaf.  It checks each exported theorem face and      *)
(*                 prints the assumption audit of every certified face;      *)
(*                 the expected audit line is Closed under the global        *)
(*                 context, printed once per theorem.                        *)
(* Dependencies:   the anti-freeze core leaf of this sandbox.                *)
(* References:     none.                                                     *)
(* Constructivity: driver face only; no statements and no proofs.            *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q <sandbox root> "" _drv_pn9.v                           *)
(* ========================================================================= *)

Require Import pn9_live_votes.

Check odd_gt_one_not_dvd_pow2.
Check bbp_antifreeze_j1.
Check bbp_antifreeze_j4.
Check bbp_antifreeze_j5.
Check bbp_antifreeze_j6.
Check all_votes_alive.

Print Assumptions odd_gt_one_not_dvd_pow2.
Print Assumptions bbp_antifreeze_j1.
Print Assumptions bbp_antifreeze_j4.
Print Assumptions bbp_antifreeze_j5.
Print Assumptions bbp_antifreeze_j6.
Print Assumptions all_votes_alive.
