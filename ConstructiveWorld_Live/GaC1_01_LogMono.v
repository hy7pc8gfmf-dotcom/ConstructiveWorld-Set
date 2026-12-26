(* ConstructiveWorld-Main - monotonicity and the basic effective bound of
   the constructive real logarithm. *)

(** * GaC1_01_LogMono: log monotonicity and the Bishop-form linear bound.

    Mission.  Strict monotonicity [gaC1_01_log_lt_mono], weak Or-form
      monotonicity [gaC1_01_log_le_mono], and the Bishop-form bound
      ln x <= x + (-1) [gaC1_01_log_le_linear_B] of the constructive
      real logarithm.

    Dependencies.  [S02_CauchyComplete], [S07_RealSetoidExpLog],
      [S14_B5BatchBlock], [GaC1_RB01_RealLeB] ([real_le_b], the
      Bishop-form order), [GaC1_RB03_LogLeLinearB].

    References.  mathlib [Log/Basic.lean] log_lt_log / log_le_log /
      log_le_sub_one_of_pos.  A1/A1le are thin consumption restatements
      of [real_log_lt_mono] (S07:6540) and the S14 [real_log_le_mono];
      the draft's Or-form A2 is constructively unavailable (one-way
      [real_le_to_le_b]; the bound would decide x = 1), recast in the
      Bishop form [real_le_b]; the strict variant A2' is dropped
      (classical trichotomy; the omission is explicit, not silent).

    Constructivity.  Every construction is carried by [Set]; predicates
      are Set-sorted ([real_eq], [real_lt], [real_le_b], [QltT]); zero
      classical choice; [coqchk] reports zero assumed constants.

    Build.  [coqc -native-compiler no -q -Q <certified vo tree> ""
      -Q <dir> "" GaC1_01_LogMono.v] compiles cleanly (exit 0), wrapped
      by [cpu_guard v3]. *)

Require Import S02_CauchyComplete.
Require Import S07_RealSetoidExpLog.
Require Import S14_B5BatchBlock.
Require Import GaC1_RB01_RealLeB.
Require Import GaC1_RB03_LogLeLinearB.

(* ===================================================================== *)
(* Section 1. Log monotonicity (consumption restatements).                *)
(* ===================================================================== *)

Section LogMono.

(* A1. Strict monotonicity: 0 < x < y  ->  ln x < ln y.                   *)
Lemma gaC1_01_log_lt_mono :
  forall (x y : Real) (Hx : real_lt real_zero x) (Hy : real_lt real_zero y),
    real_lt x y -> real_lt (real_log x Hx) (real_log y Hy).
Proof.
  intros x y Hx Hy Hlt.
  unfold real_log.
  exact (real_log_lt_mono x y Hx Hy Hlt).
Qed.

(* A1le. Weak monotonicity: 0 < x, 0 < y, x <= y  ->  ln x <= ln y        *)
(*       (Or-form carried through from the S14 statement).                *)
Lemma gaC1_01_log_le_mono :
  forall (a b : Real) (Ha : real_lt real_zero a) (Hb : real_lt real_zero b),
    real_le a b -> real_le (real_log a Ha) (real_log b Hb).
Proof.
  intros a b Ha Hb Hab.
  exact (real_log_le_mono a b Ha Hb Hab).
Qed.

End LogMono.

(* ===================================================================== *)
(* Section 2. The basic effective bound (Bishop form).                    *)
(* ===================================================================== *)

Section LogLinear.

(* A2. ln x <= x + (-1) for 0 < x, in the Bishop form real_le_b.          *)
(*     This is the constructively correct reading of the draft's          *)
(*     statement A2; the Or-form reading would decide x = 1.              *)
Lemma gaC1_01_log_le_linear_B :
  forall (x : Real) (Hx : real_lt real_zero x),
    real_le_b (real_log x Hx) (real_plus x (real_opp real_one)).
Proof.
  intros x Hx.
  exact (real_log_le_linear_B x Hx).
Qed.

End LogLinear.
