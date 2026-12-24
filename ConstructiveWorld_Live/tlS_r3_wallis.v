(* Mission.  Top-level assumption-verification module importing the
     Wallis-Stirling component modules and running Print Assumptions on all
     main theorems.
   Dependencies.  Stdlib (QArith, Qround, Qfield, ZArith, Lia, Lqa),
     cwb_cp89_lnkit, tlS_r3_wallis_def, tlS_r3_wallis_fact_leaf,
     tlS_r3_wallis_w, tlS_r3_wallis_wpos, tlS_r3_wallis_wsplit,
     tlS_r3_wallis_wsand, tlS_r3_wallis_wsmall, and tlS_r3_wallis_pts.
   References.  J. Wallis (1656), Arithmetica Infinitorum; H. Robbins (1955),
     A remark on Stirling's formula, Amer. Math. Monthly 62(1):26-29.
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment, and classical imports.
   Build.  coqc -native-compiler no -q -Q . "" tlS_r3_wallis.v
     (Rocq 9.3.0), checked with coqchk -bytecode-compiler yes -o, in
     topological dependency order. *)
From Stdlib Require Import QArith.QArith QArith.Qround.
From Stdlib Require Import QArith.Qfield.
From Stdlib Require Import ZArith.
From Stdlib Require Import Lia Lqa.

Require Import cwb_cp89_lnkit.
Require Import cwb_cp89_lnkit.
Require Import tlS_r3_wallis_def.
Require Import tlS_r3_wallis_fact_leaf.
Require Import tlS_r3_wallis_w.
Require Import tlS_r3_wallis_wpos.
Require Import tlS_r3_wallis_wsplit.
Require Import tlS_r3_wallis_wsand.
Require Import tlS_r3_wallis_wsmall.
Require Import tlS_r3_wallis_pts.

(* ==================== 7. assumption verification of all main theorems ==================== *)

Print Assumptions tlS_hyp_stirling.
Print Assumptions tlR_wterm_ge1.
Print Assumptions tlR_wterm_lt1.
Print Assumptions tlR_wallis_ge1.
Print Assumptions tlR_wallis_one_lt.
Print Assumptions tlR_wallis_mono.
Print Assumptions tlR_wclose_mono.
Print Assumptions tlR_wallis_close_dec.
Print Assumptions tlR_wallis_fact.
Print Assumptions tlR_w_pos.
Print Assumptions tlR_w_split.
Print Assumptions tlR_w_sandwich.
Print Assumptions tlR_wclose_small.
Print Assumptions tlR_hyp_stirling_h1.
Print Assumptions tlR_hyp_stirling_h2.
Print Assumptions tlR_hyp_stirling_h3.
