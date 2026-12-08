(* ========================================================================= *)
(* Mission:        extraction probe for the BBP live-vote anti-freeze        *)
(*                 core leaf.  It extracts every exported theorem face in    *)
(*                 one command; the expected extraction face is pure bool    *)
(*                 and nat with zero Obj.magic occurrences in the emitted    *)
(*                 OCaml files.  Scan the freshly emitted .ml and .mli       *)
(*                 files after the compile pass and register the count.      *)
(* Dependencies:   the anti-freeze core leaf of this sandbox.                *)
(* References:     none.                                                     *)
(* Constructivity: probe face only; no statements and no proofs.             *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q <sandbox root> "" _drv_pn9x.v                          *)
(* ========================================================================= *)

From Stdlib Require Import Extraction.
Require Import pn9_live_votes.

Separate Extraction odd_gt_one_not_dvd_pow2 bbp_antifreeze_j1 bbp_antifreeze_j4 bbp_antifreeze_j5 bbp_antifreeze_j6 all_votes_alive.
