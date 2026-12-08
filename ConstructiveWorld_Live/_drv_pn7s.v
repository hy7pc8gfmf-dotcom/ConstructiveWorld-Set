(* ========================================================================= *)
(* Mission:        Joint verification driver for the insertion-stability     *)
(*                 leaf: loads pn7_insertion_stability, checks every         *)
(*                 exported definition and theorem, validates the insertion  *)
(*                 bound numerically with an explicit digit stream and an    *)
(*                 explicit block at position 100 of length 7 via vm_compute *)
(*                 (prints the truncation difference and the bound), runs    *)
(*                 Print Assumptions on each main theorem, and extracts      *)
(*                 truncVal and insertAt via Separate Extraction.            *)
(* Dependencies:   Rocq Stdlib (Extraction), C0_SetOrderQ,                   *)
(*                 pn7_insertion_stability.                                  *)
(* References:     Geometric-series tail bounds for positional numeral       *)
(*                 systems (standard base-b truncation error estimates).     *)
(* Constructivity: Zero assumption imports expected on every audit (literal output       *)
(*                 Closed under the global context); vm_compute numerical    *)
(*                 validation runs on closed Q terms only; Obj.magic-free    *)
(*                 OCaml extraction of truncVal and insertAt.                *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q . "" _drv_pn7s.v                                       *)
(* ========================================================================= *)

From Stdlib Require Import Extraction Bool PArith NArith ZArith QArith Qpower Qabs Qround Lia Lqa.
Require Import C0_SetOrderQ pn7_insertion_stability.

(* ------------------------------------------------------------------------- *)
(* 1. Signature Checks: Definitions                                          *)
(* ------------------------------------------------------------------------- *)

Check injN.
Check bpw.
Check wgt.
Check truncVal.
Check insertAt.
Check geomSum.

(* ------------------------------------------------------------------------- *)
(* 2. Signature Checks: Carrier and Division Lemmas                          *)
(* ------------------------------------------------------------------------- *)

Check injN_nonneg.
Check injN_le_mono.
Check injN_ge1_nz.
Check pn7_leb_intro.
Check pn7_ltb_intro.
Check bpw_ge1.
Check bpw_pos.
Check bpw_nz.
Check bpw_mono.
Check div_mul_one.
Check div_sub.
Check abs_div.
Check digit_diff_abs.
Check qmul_eq0_l.
Check qmul_cancel_r.
Check qleS_cancel_r.
Check qleS_zero_mul.
Check qinv_split.
Check qinv_anti.

(* ------------------------------------------------------------------------- *)
(* 3. Signature Checks: Power, Weight, and Ratio Lemmas                      *)
(* ------------------------------------------------------------------------- *)

Check bpw_add.
Check bpw_succ.
Check injN_add.
Check injN_sub_eq.
Check ratio_pos.
Check ratio_ge1.
Check ratio_mul_cancel.
Check injN_ge1_pos.
Check wgt_pos.
Check wgt_le_one.
Check wgt_0.
Check wgt_succ.
Check wgt_add.
Check wgt_anti.

(* ------------------------------------------------------------------------- *)
(* 4. Signature Checks: Truncation, Geometric Sums, Master Bound             *)
(* ------------------------------------------------------------------------- *)

Check truncVal_0_eq.
Check truncVal_succ_eq.
Check truncVal_ext_eq.
Check geomSum_0_eq.
Check geomSum_succ_eq.
Check geomSum_scaled_eq.
Check geomSum_scale.
Check tdiff_chain_wgt.
Check tdiff_tail_bound.

(* ------------------------------------------------------------------------- *)
(* 5. Signature Checks: Insertion and Main Theorems                          *)
(* ------------------------------------------------------------------------- *)

Check insertAt_prefix.
Check insertAt_mid.
Check insertAt_tail.
Check insertAt_range.
Check insertAt_agree_prefix.
Check agree_prefix_bound.
Check insertion_value_bound.
Check run_block_specialization.
Check run_block_contribution.
Check macro_stability_epsilon.

(* ------------------------------------------------------------------------- *)
(* 6. Numeric Validation: Explicit Stream and Block at N = 100, m = 7        *)
(*                                                                           *)
(* Insertion position s = 100, block length m = 7, check depth K = s + m + 5 *)
(* (= 112, covering the whole inserted block plus five shifted tail digits). *)
(* Base b = 10.  The explicit stream alternates the digits 3 and 7 by        *)
(* parity; the explicit block carries the digit pattern 9/1.                 *)
(* ------------------------------------------------------------------------- *)

Definition sTest : N := 100%N.
Definition mTest : N := 7%N.
Definition KTest : N := (sTest + mTest + 5)%N.

Definition dTest (n : N) : N := if N.eqb (N.modulo n 2) 0 then 3 else 7.

Definition wTest (j : N) : N := if N.eqb (N.modulo (j + 5) 3) 0 then 9 else 1.

Lemma dTest_range : forall n : N, NltS (dTest n) 10%N.
Proof.
  intro n. unfold dTest, NltS.
  destruct (N.eqb (N.modulo n 2) 0).
  - exact (booleq_refl true).
  - exact (booleq_refl true).
Defined.

Lemma wTest_range : forall j : N, NltS (wTest j) 10%N.
Proof.
  intro j. unfold wTest, NltS.
  destruct (N.eqb (N.modulo (j + 5) 3) 0).
  - exact (booleq_refl true).
  - exact (booleq_refl true).
Defined.

Lemma rangeTen : NleS 2%N 10%N.
Proof. exact (booleq_refl true). Defined.

Definition dIns : N -> N := insertAt dTest wTest sTest mTest.

Definition tdiffTest : Q :=
  Qabs (truncVal 10%N dIns KTest - truncVal 10%N dTest KTest).

Definition boundTest : Q :=
  (2 # 1) * wgt 10%N sTest * (injN 10%N / injN (10%N - 1)%N).

Lemma testInstance : QleS tdiffTest boundTest.
Proof.
  exact (insertion_value_bound 10%N dTest wTest sTest mTest rangeTen
           dTest_range wTest_range KTest).
Defined.

(* Runtime validation: vm_compute derives the comparison boolean directly   *)
(* from the closed rational terms; reflexivity certifies the printed true.  *)
Lemma testBool : Qle_bool tdiffTest boundTest = true.
Proof. vm_compute. reflexivity. Defined.

(* Printed faces: signed truncation difference, its absolute value, the     *)
(* bound 2 * 10^-100 * 10/9, and the computed comparison boolean.           *)
Eval vm_compute in (truncVal 10%N dIns KTest - truncVal 10%N dTest KTest).
Eval vm_compute in tdiffTest.
Eval vm_compute in boundTest.
Eval vm_compute in (Qle_bool tdiffTest boundTest).

(* ------------------------------------------------------------------------- *)
(* 7. Axiom-Freedom Audits: All Main Theorems                                *)
(* ------------------------------------------------------------------------- *)

Print Assumptions truncVal_ext_eq.
Print Assumptions tdiff_tail_bound.
Print Assumptions agree_prefix_bound.
Print Assumptions insertion_value_bound.
Print Assumptions run_block_specialization.
Print Assumptions run_block_contribution.
Print Assumptions macro_stability_epsilon.

(* ------------------------------------------------------------------------- *)
(* 8. OCaml Extraction                                                       *)
(* ------------------------------------------------------------------------- *)

Extraction Language OCaml.
Separate Extraction truncVal insertAt.
