(* Mission.  Define the certified rational lower and upper bracket endpoints
     tlR_w_lo and tlR_w_hi for log(2 * pi) via the Wallis product at depth 40.
   Dependencies.  Stdlib (QArith, Qround, Qfield, ZArith, Lia, Lqa),
     cwb_cp89_lnkit, tlS_r3_wallis_def, and tlS_r3_wallis_fact_leaf.
   References.  J. Wallis (1656), Arithmetica Infinitorum; H. Robbins (1955),
     A remark on Stirling's formula, Amer. Math. Monthly 62(1):26-29.
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment, and classical imports.
   Build.  coqc -native-compiler no -q -Q . "" tlS_r3_wallis_w.v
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
Open Scope Q_scope.

(* ==================== 4. the certified bracket of the constant ==================== *)

(* Lower bound: twice the ln 2 lower bound from cwb_cp89_lnkit plus the
   artanh lower bound of the Wallis product at depth 40. *)
Definition tlR_w_lo : Q := 2 * ln2_lo + tlS_lb 40 (tlR_wallis 40).

(* Upper bound: twice the ln 2 upper bound from cwb_cp89_lnkit plus the
   artanh upper bound of the Wallis product multiplied by the companion factor. *)
Definition tlR_w_hi : Q :=
  2 * ln2_hi + tlS_ub 40 (tlR_wallis 40 * tlR_wclose 40).

