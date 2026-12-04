(* ========================================================================= *)
(* Module   : abl_R2Bishop_unfinished_01                                     *)
(* Mission. Two Bishop-order closures over the constructive real line Real  *)
(*   (a sigT of a rational Cauchy sequence), where x <=_B y is real_le_b x y *)
(*   ("x < y + eps for every modulus eps > 0"): rb_le_b_mult_r, right        *)
(*   multiplication by c >= 0 preserves <=_B (the strict branch scales the   *)
(*   modulus to eps * c^{-1}, the zero branch collapses both sides to 0);    *)
(*   rb_valid_up, budget validity of the gain value (1 - kappa)^k * TV0 at   *)
(*   a level j carries to every later level j'' via closed power monotonicity. *)
(* Dependencies. S01_BaseRing (NatLe, Set-level And/Or), S02_CauchyComplete  *)
(*   (Real, real_lt/real_le/real_eq, ring operations, transports),           *)
(*   S03_QExp (real_inv_pos, real_inv_pos_pos), S07_RealSetoidExpLog         *)
(*   (RealSetoid real_eq_plus_compat / real_eq_mult_compat,                  *)
(*   real_mult_lt_compat, real_mult_positive), UpRealLeB (real_le_b,         *)
(*   real_lt_plus_r_zero), UpRealLeB2 (real_le_b_trans), G07_KLWall          *)
(*   (klst_r_pqx_eq_q, powb_pow), KLWallClosed (klc_closed_powb_mono),       *)
(*   R2BishopLogSel (rb_delta0, rb_gval, rb_mult_zero_r,                     *)
(*   rb_mult_plus_distr_r); Stdlib Extraction.                               *)
(* References. R2BishopLogSel.v:295 (rb_delta0, rb_gval); KLWallClosed.v:412 *)
(*   (klc_closed_powb_mono).                                                 *)
(* Constructivity. Statement faces are Set-carried throughout: real_lt is a  *)
(*   sigT over a rational witness slot holding QltT (the landed S02 form,    *)
(*   QltT x y := Id (Qlt_bool x y) true), real_le is the Set-level sum       *)
(*   real_lt + real_eq; the proofs only destructure these Set inductives,    *)
(*   so both lemmas close Defined -- no Qed anywhere, no Prop statement,     *)
(*   zero axioms, zero classical logic.                                      *)
(* Build. rocq c -native-compiler no -q -Q <Set tree root> ""                *)
(*   abl_R2Bishop_unfinished_01.v (single shot; this directory as workdir);  *)
(*   the trailing Extraction unit lands in this directory.                   *)
(* ========================================================================= *)

From Stdlib Require Import Extraction.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
Require Import UpRealLeB.
Require Import UpRealLeB2.
Require Import G07_KLWall.
Require Import KLWallClosed.
Require Import R2BishopLogSel.

Open Scope nat_scope.

(* ============================================================ *)
(* Part A: rb_le_b_mult_r -- right multiplication preserves <=_B *)
(*   Split on the Set-level sum real_le real_zero c.            *)
(* ============================================================ *)

Lemma rb_le_b_mult_r : forall (x y c : Real),
  real_le_b x y -> real_le real_zero c ->
  real_le_b (real_mult x c) (real_mult y c).
Proof.
  intros x y c Hxy Hc.
  unfold real_le_b in Hxy. unfold real_le_b.
  intros eps Heps.
  destruct Hc as [Hcpos | Hceq].
  - (* strict branch: 0 < c; scale the modulus to eps * c^{-1} *)
    assert (Hcinvpos : real_lt real_zero (real_inv_pos c Hcpos))
      by exact (real_inv_pos_pos c Hcpos).
    assert (Hepos : real_lt real_zero
             (real_mult eps (real_inv_pos c Hcpos)))
      by exact (real_mult_positive eps (real_inv_pos c Hcpos) Heps Hcinvpos).
    pose proof (Hxy (real_mult eps (real_inv_pos c Hcpos)) Hepos) as Hlt.
    assert (Hmeps : real_eq
             (real_mult (real_mult eps (real_inv_pos c Hcpos)) c) eps).
    { apply (real_eq_trans
              (real_mult (real_mult eps (real_inv_pos c Hcpos)) c)
              (real_mult c (real_mult eps (real_inv_pos c Hcpos))) eps).
      - apply real_mult_comm.
      - exact (klst_r_pqx_eq_q c eps Hcpos). }
    apply (real_lt_eq_lt
            (real_mult x c)
            (real_plus (real_mult y c)
              (real_mult (real_mult eps (real_inv_pos c Hcpos)) c))
            (real_plus (real_mult y c) eps)).
    + apply (real_lt_eq_lt
              (real_mult x c)
              (real_mult (real_plus y (real_mult eps (real_inv_pos c Hcpos))) c)
              (real_plus (real_mult y c)
                (real_mult (real_mult eps (real_inv_pos c Hcpos)) c))).
      * apply (real_mult_lt_compat
                 x (real_plus y (real_mult eps (real_inv_pos c Hcpos))) c
                 Hlt Hcpos).
      * exact (rb_mult_plus_distr_r y (real_mult eps (real_inv_pos c Hcpos)) c).
    + apply (RealSetoid.real_eq_plus_compat (real_mult y c)
              (real_mult (real_mult eps (real_inv_pos c Hcpos)) c)
              (real_mult y c) eps).
      * apply real_eq_refl.
      * exact Hmeps.
  - (* zero branch: c == 0; both sides collapse to zero *)
    assert (Hxz : real_eq (real_mult x c) real_zero).
    { apply (real_eq_trans (real_mult x c) (real_mult x real_zero) real_zero).
      - exact (RealSetoid.real_eq_mult_compat x c x real_zero (real_eq_refl x)
                (real_eq_sym real_zero c Hceq)).
      - exact (rb_mult_zero_r x). }
    assert (Hyz : real_eq (real_mult y c) real_zero).
    { apply (real_eq_trans (real_mult y c) (real_mult y real_zero) real_zero).
      - exact (RealSetoid.real_eq_mult_compat y c y real_zero (real_eq_refl y)
                (real_eq_sym real_zero c Hceq)).
      - exact (rb_mult_zero_r y). }
    assert (Hple : real_lt real_zero (real_plus (real_mult y c) eps)).
    { apply (real_eq_lt_lt real_zero (real_mult y c)
              (real_plus (real_mult y c) eps)).
      - apply real_eq_sym. exact Hyz.
      - exact (real_lt_plus_r_zero (real_mult y c) eps Heps). }
    apply (real_eq_lt_lt (real_mult x c) real_zero
            (real_plus (real_mult y c) eps)).
    + exact Hxz.
    + exact Hple.
Defined.

(* ============================================================ *)
(* Part B: budget validity at a level, and its upward closure   *)
(* ============================================================ *)

(* Level k gain value (1 - kappa)^k * TV0 meets the budget. *)
Definition rb_valid_at (kappa TV0 budget : Real) (k : nat) : Set :=
  real_le_b (rb_gval kappa TV0 k) budget.

Lemma rb_valid_up : forall (kappa TV0 budget : Real) (j j'' : nat),
  real_lt real_zero kappa -> real_lt kappa real_one ->
  NatLe j j'' -> real_le real_zero TV0 ->
  rb_valid_at kappa TV0 budget j -> rb_valid_at kappa TV0 budget j''.
Proof.
  intros kappa TV0 budget j j'' Hk0 Hk1 Hjj HTV0 Hvalid.
  unfold rb_valid_at in Hvalid |- *.
  pose proof (klc_closed_powb_mono kappa j j'' (inl Hk0) (inl Hk1) Hjj) as Hmono.
  exact (real_le_b_trans (rb_gval kappa TV0 j'') (rb_gval kappa TV0 j) budget
          (rb_le_b_mult_r (powb_pow (rb_delta0 kappa) j'')
                          (powb_pow (rb_delta0 kappa) j) TV0 Hmono HTV0)
          Hvalid).
Defined.

(* ============================================================ *)
(* Extraction unit: the two Set-carried conclusions             *)
(* ============================================================ *)

Extraction "abl_R2Bishop_order_mult_valid.ml" rb_le_b_mult_r rb_valid_up.

(* ============================================================ *)
(* Assumption audit: each conclusion must be closed             *)
(* ============================================================ *)

Print Assumptions rb_le_b_mult_r.
Print Assumptions rb_valid_up.
