(* ========================================================================= *)
(* pn10_window_localize_face.v                                               *)
(* Mission:        The pn10 window-localize faces W1-W3 (the pinned          *)
(*                 statement set of pn10_COMMON_DATA.md section 2,           *)
(*                 PA target >= 4): the pinned window scale W :=             *)
(*                 N.log2 n / 2 (log4 discretization), its monotonicity      *)
(*                 and logarithmic-growth faces W1, the C-RV-prime           *)
(*                 boundary coincidence face W2 (the sharp extinction        *)
(*                 threshold 2^(2W-3) stays strictly below n once n >= 8),   *)
(*                 and the log-closedness synthesis W3 (2^(2W) <= n).        *)
(* Carrier:        all statement faces ride the N type with the Set          *)
(*                 comparators NleS/NltS (zero Prop leakage on the           *)
(*                 statement face; the pn0 bridges ctb_nles_intro/elim       *)
(*                 and ctb_nlt_intro/elim carry the raw-order side).         *)
(* Statement faces: W1a NleS (win_width n) (win_width m) for NleS n m;       *)
(*                  W1b NleS (win_width (2*n)) (N.succ (win_width n))        *)
(*                     for NleS 2 n;                                         *)
(*                  W2  NltS (2 ^ (2 * win_width n - 3)) n for NleS 8 n;     *)
(*                  W3  NleS (2 ^ (2 * win_width n)) n for NleS 2 n.         *)
(* Source routing: pn10_COMMON_DATA.md section 1 pins the window scale       *)
(*   W := N.log2 n / 2 (log4 discretization, same log4 critical family       *)
(*   as the C-RV-prime domain boundary floor(log4(2N))).  The sharp          *)
(*   extinction threshold 2^(2W-3) with slot j* = 2^(2W-3) - 2 is the        *)
(*   certified band face of F_d3_2_extinction_sharp (the f2 family); the     *)
(*   coincidence registered here is the N-level placement of that            *)
(*   threshold inside the window domain, so the certified band leaf and      *)
(*   the pinned window scale meet on one domain boundary.                    *)
(* References:     pn10_COMMON_DATA.md section 2; the anchor-periodization   *)
(*   and recent-window synthesis documents of 12-06; F_d3_2        *)
(*   (C_RV2_extinction_band family) for the threshold meaning.               *)
(* Constructivity: Zero assumption imports, Set-carried statement faces only, proofs    *)
(*   end Defined, no classical machinery.                                    *)
(* Build:          python gate_recipe.py pn10_window_localize_face          *)
(*   to1assembly  (coqc -native-compiler no -bytecode-compiler yes -q        *)
(*   -Q sandbox "").                                                         *)
(* ========================================================================= *)

Require Import C0_SetOrderQ pn0_carrier_toolbox pn3_atan_series.
From Stdlib Require Import Bool NArith Lia List.

Open Scope N_scope.

(* ----------------------------------------------------------------- *)
(* Section A.  The pinned window scale                                *)
(* ----------------------------------------------------------------- *)

(* W := N.log2 n / 2 (pn10_COMMON_DATA.md:19, log4 discretization).      *)
Definition win_width (n : N) : N := N.log2 n / 2.

(* ----------------------------------------------------------------- *)
(* Section B.  W1: monotonicity and logarithmic growth                *)
(* ----------------------------------------------------------------- *)

Theorem W1_window_monotone : forall n m : N, NleS n m ->
  NleS (win_width n) (win_width m).
Proof.
  intros n m H. unfold win_width.
  apply ctb_nles_intro. apply N.div_le_mono.
  - lia.
  - apply N.log2_le_mono. exact (ctb_nles_elim _ _ H).
Defined.

Theorem W1_window_log_growth : forall n : N, NleS 2%N n ->
  NleS (win_width (2 * n)) (N.succ (win_width n)).
Proof.
  intros n H. unfold win_width.
  apply ctb_nles_intro.
  assert (Hpos : (0 < n)%N).
  { pose proof (ctb_nles_elim _ _ H). lia. }
  rewrite (N.log2_double n Hpos).
  apply N.div_le_upper_bound.
  - lia.
  - assert (H2 : (2 <> 0)%N) by discriminate.
    pose proof (N.div_mod (N.log2 n) 2 H2) as Hdm.
    pose proof (N.mod_upper_bound (N.log2 n) 2 H2) as Hmb.
    lia.
Defined.

(* ----------------------------------------------------------------- *)
(* Section C.  W3: log-closedness (2^(2W) <= n)                       *)
(* ----------------------------------------------------------------- *)

Theorem W3_window_inside : forall n : N, NleS 2%N n ->
  NleS (2 ^ (2 * win_width n)) n.
Proof.
  intros n H.
  assert (H2 : (2 <= n)%N) by (pose proof (ctb_nles_elim _ _ H); lia).
  assert (Hpos : (0 < n)%N) by lia.
  destruct (N.log2_spec n Hpos) as [Hlo _].
  assert (Hw : (2 * win_width n <= N.log2 n)%N).
  { unfold win_width.
    assert (H2nz : (2 <> 0)%N) by discriminate.
    pose proof (N.div_mod (N.log2 n) 2 H2nz) as Hdm.
    assert (Hstep : (2 * (N.log2 n / 2)
                      <= 2 * (N.log2 n / 2) + N.log2 n mod 2)%N)
      by (apply N.le_add_r).
    rewrite <- Hdm in Hstep.
    exact Hstep. }
  apply ctb_nles_intro.
  apply (N.le_trans _ (2 ^ N.log2 n)).
  - apply N.pow_le_mono_r.
    + discriminate.
    + exact Hw.
  - exact Hlo.
Defined.

(* ----------------------------------------------------------------- *)
(* Section D.  W2: C-RV-prime boundary coincidence (the sharp         *)
(* extinction threshold 2^(2W-3) sits strictly below n)               *)
(* ----------------------------------------------------------------- *)

Theorem W2_threshold_below : forall n : N, NleS 8%N n ->
  NltS (2 ^ (2 * win_width n - 3)) n.
Proof.
  intros n H.
  assert (H8 : (8 <= n)%N) by exact (ctb_nles_elim _ _ H).
  assert (Hn2 : NleS 2%N n) by (apply ctb_nles_intro; lia).
  pose proof (W3_window_inside n Hn2) as Hw3.
  pose proof (ctb_nles_elim _ _ Hw3) as Hw3raw.
  destruct (N.leb 4%N (2 * win_width n)) eqn:Ecase.
  - (* dense branch: 2^(2W) = 8 * 2^(2W-3), so the threshold is <= n/8 *)
    assert (Hw4 : (4 <= 2 * win_width n)%N).
    { apply N.leb_le. rewrite Ecase. reflexivity. }
    assert (Esplit : (2 * win_width n = 3 + (2 * win_width n - 3))%N) by lia.
    rewrite Esplit in Hw3raw.
    rewrite N.pow_add_r in Hw3raw.
    assert (E8 : (2 ^ 3)%N = 8%N) by reflexivity.
    rewrite E8 in Hw3raw.
    assert (Hpos : (0 < 2 ^ (2 * win_width n - 3))%N).
    { assert (Hnz : (2 ^ (2 * win_width n - 3))%N <> 0%N)
        by (apply N.pow_nonzero; discriminate).
      lia. }
    apply ctb_nlt_intro.
    lia.
  - (* shallow branch: W <= 1, the N threshold truncates to 2^0 = 1 *)
    assert (Hnot : ~ (4 <= 2 * win_width n)%N).
    { intro Hc. exact (proj1 (N.leb_nle 4 (2 * win_width n)) Ecase Hc). }
    assert (Ezero : (2 * win_width n - 3 = 0)%N) by lia.
    rewrite Ezero.
    rewrite N.pow_0_r.
    apply ctb_nlt_intro.
    lia.
Defined.

(* ----------------------------------------------------------------- *)
(* Section E.  Witness computation rows (o1 closer recast, additive)  *)
(* ----------------------------------------------------------------- *)

(* The rows carry the recast witness computation face required by the   *)
(* value gate: the pinned window scale evaluated on the log4 powers of  *)
(* two, plus the W2/W3 threshold rows at the same nodes, all through    *)
(* this leaf's own symbols (win_width, two_pow).  Expected-value pins   *)
(* are exact integer judgments recomputed in the recomputation script   *)
(* scripts/o1closer_witness_values.py (zero floating point).            *)

Definition two_pow (k : N) : N := 2 ^ k.

Definition wWin_ladder : list N :=
  win_width (two_pow 6) :: win_width (two_pow 8) :: win_width (two_pow 10)
    :: win_width (two_pow 12) :: win_width (two_pow 16)
    :: win_width (two_pow 20) :: win_width (two_pow 24) :: nil.

Definition wWin_threshold_row : list N :=
  two_pow (2 * win_width (two_pow 12) - 3)
    :: two_pow (2 * win_width (two_pow 16) - 3)
    :: two_pow (2 * win_width (two_pow 20) - 3) :: nil.

Lemma wWin_pin_12 : BoolEq (N.eqb (win_width (two_pow 12)) 6) true.
Proof. vm_compute. reflexivity. Defined.

Lemma wWin_pin_20 : BoolEq (N.eqb (win_width (two_pow 20)) 10) true.
Proof. vm_compute. reflexivity. Defined.

Lemma wWin_w3_tight_pin :
  BoolEq (N.eqb (two_pow (2 * win_width (two_pow 12))) (two_pow 12)) true.
Proof. vm_compute. reflexivity. Defined.

Lemma wWin_w2_below_pin :
  BoolEq (N.ltb (two_pow (2 * win_width (two_pow 16) - 3)) (two_pow 16)) true.
Proof. vm_compute. reflexivity. Defined.

Print Assumptions W1_window_monotone.
Print Assumptions W1_window_log_growth.
Print Assumptions W3_window_inside.
Print Assumptions W2_threshold_below.
Print Assumptions wWin_pin_12.
Print Assumptions wWin_pin_20.
Print Assumptions wWin_w3_tight_pin.
Print Assumptions wWin_w2_below_pin.
