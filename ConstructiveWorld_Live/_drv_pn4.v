(* ========================================================================= *)
(* Mission:        Audit driver for the fourth-layer uniform abstract        *)
(*                 perturbation-orbit interface leaf: re-registers the three *)
(*                 main theorem faces (gap criterion, Stoneham alpha_{2,3}   *)
(*                 instantiation, BBP(pi) linear-density failure) and        *)
(*                 re-prints the assumption audit for the closed-context     *)
(*                 green judgment.                                           *)
(* Dependencies:   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,        *)
(*                 Qpower, Qabs, Qround, Lia), pn4_uniform_interface.        *)
(* References:     Stoneham alpha_{2,3}; Bailey-Borwein-Plouffe;             *)
(*                 Bailey-Crandall orbit hypothesis literature.              *)
(* Constructivity: Zero assumption imports, zero declarations of its own; the driver     *)
(*                 only consumes certified results and re-audits them.       *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q <sandbox> "" _drv_pn4.v                                *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Lia.
Require Import pn4_uniform_interface.

(* ------------------------------------------------------------------------- *)
(* 1. Interface Consumption Face (registration sanity, all Set-carried)      *)
(* ------------------------------------------------------------------------- *)

Definition drv_stoneham_family : PerturbFamily := stoneham_family.
Definition drv_stoneham_interface : GapInterface stoneham_family 2%N :=
  stoneham_gap_interface.
Definition drv_bbp_family : PerturbFamily := bbp_family 4%N 1%N.

(* Orbit carrier: both families drive the same frac(b * x_n + t_n) orbit. *)
Definition drv_stoneham_orbit : N -> Q -> Q :=
  family_orbit stoneham_family.
Definition drv_bbp_orbit : N -> Q -> Q :=
  family_orbit (bbp_family 4%N 1%N).

(* ------------------------------------------------------------------------- *)
(* 2. Main Theorem Face (statement re-verification by Check)                 *)
(* ------------------------------------------------------------------------- *)

Check gap_criterion_cauchy.
Check stoneham_family_satisfies_gap.
Check bbp_family_fails_gap.

(* ------------------------------------------------------------------------- *)
(* 3. Assumption Audit                                                       *)
(* ------------------------------------------------------------------------- *)

Print Assumptions gap_criterion_cauchy.
Print Assumptions gap_criterion_partial_cauchy.
Print Assumptions gap_weight_step.
Print Assumptions stoneham_family_satisfies_gap.
Print Assumptions stoneham_family_satisfies_gap_partial.
Print Assumptions bbp_family_fails_gap.
Print Assumptions bbp_family_rejects_gap_interface.
