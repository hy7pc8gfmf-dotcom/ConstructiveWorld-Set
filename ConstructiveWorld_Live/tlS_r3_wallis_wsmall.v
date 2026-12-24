(* Mission.  Certify the rational upper bound tlR_wclose 40 - 1 < 1 / 80 on
     the depth-40 Wallis companion factor.
   Dependencies.  Stdlib (QArith, Qround, Qfield, ZArith, Lia, Lqa),
     cwb_cp89_lnkit, and tlS_r3_wallis_def.
   References.  J. Wallis (1656), Arithmetica Infinitorum; H. Robbins (1955),
     A remark on Stirling's formula, Amer. Math. Monthly 62(1):26-29.
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment, and classical imports.
   Build.  coqc -native-compiler no -q -Q . "" tlS_r3_wallis_wsmall.v
     (Rocq 9.3.0), checked with coqchk -bytecode-compiler yes -o, in
     topological dependency order. *)
From Stdlib Require Import QArith.QArith QArith.Qround.
From Stdlib Require Import QArith.Qfield.
From Stdlib Require Import ZArith.
From Stdlib Require Import Lia Lqa.

Require Import cwb_cp89_lnkit.
Require Import tlS_r3_wallis_def.

Open Scope Q_scope.

Lemma tlR_wclose_small : QltT (tlR_wclose 40 - 1) (1 / 80).
Proof. vm_compute. apply id_refl. Qed.
