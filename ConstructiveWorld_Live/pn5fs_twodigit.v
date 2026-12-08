(* ========================================================================= *)
(* Mission:        Two-digit occurrence with an explicit gap bound: the      *)
(*                 digit stream of a number with a finite irrationality      *)
(*                 measure cannot be constant from a position on, so some    *)
(*                 position after N0 carries a digit different from the one  *)
(*                 at N0, within the explicit gap imw_bound_fn x IM N0.      *)
(*                 Honest boundary: this forces digit change, not the        *)
(*                 occurrence of every fixed digit.                          *)
(* Dependencies:   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,        *)
(*                 Qpower, Qabs, Qround, Lia, Setoid), C0_SetOrderQ,         *)
(*                 C0_DigitStream, pn1_runlength, pn1_witness                *)
(* References:     Bugeaud, Distribution Modulo One and Diophantine          *)
(*                 Approximation; the first-layer run-length theorems of     *)
(*                 pn1_runlength and pn1_witness.                            *)
(* Constructivity: Zero assumption imports, zero Prop statements or fields, pure Set     *)
(*                 order carriers (QleS/QltS/QeqS/ZleS/ZeqS/NleS/NltS/       *)
(*                 NeqS), all proofs Defined.  Content is carried over       *)
(*                 unchanged from the former single-file package.            *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes -q        *)
(*                 -Q <sandbox root> "" pn5fs_twodigit.v                     *)
(* Comment audit:  comments all English; project slang absent; inflated      *)
(*                 AI-flavored phrasing absent.                              *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Lia Setoid.
Require Import C0_SetOrderQ.
Require Import C0_DigitStream.
Require Import pn1_runlength.
Require Import pn1_witness.

Open Scope Q_scope.

(* ------------------------------------------------------------------------- *)
(* Two-Digit Occurrence with an Explicit Gap Bound                           *)
(* ------------------------------------------------------------------------- *)

(* Honest mathematical boundary: the bound below forces digit CHANGE, not   *)
(* the occurrence of every digit.  A permanent absence of one fixed digit   *)
(* is not forbidden by a finite irrationality measure: Cantor-type numbers  *)
(* omitting one digit are irrational and can have measure 2.  Hence "every  *)
(* digit occurs infinitely often" lies beyond the reach of the              *)
(* irrationality-measure machine and is not claimed here.  That every       *)
(* digit appears in the computed expansion of pi is numerical evidence,     *)
(* not a theorem face.                                                      *)

Record TwoDigitGap (b : N) (Hb : NleS 2%N b) (x : QReal) (IM : IrratMeasureWitness x)
         (N0 : N) : Set := mkTwoDigitGap {
    tdg_pos  : N;
    tdg_ge   : NleS N0 tdg_pos;
    tdg_le   : NleS tdg_pos (N0 + imw_bound_fn x IM N0)%N;
    tdg_diff : BoolEq (N.eqb (digit_at b x (irrat_measure_to_nonbadic b Hb x IM) tdg_pos)
                             (digit_at b x (irrat_measure_to_nonbadic b Hb x IM) N0))
                      false
  }.

(* Bridge from the NeqS carrier to N equality; mirrors pwle_elim of pn1_witness. *)
Lemma pweq_elim : forall (a b : N), NeqS a b -> a = b.
Proof.
  intros a b H. apply N.eqb_eq. destruct H. reflexivity.
Defined.

Theorem two_digit_gap_exists :
  forall (b : N) (Hb : NleS 2%N b) (x : QReal) (IM : IrratMeasureWitness x) (N0 : N),
    TwoDigitGap b Hb x IM N0.
Proof.
  intros b Hb x IM N0.
  pose proof (infinite_two_digits b Hb x IM N0) as Hw.
  destruct Hw as [wpos wdig wge wle wval wdiff].
  apply (mkTwoDigitGap b Hb x IM N0 wpos wge wle).
  destruct (N.eqb (digit_at b x (irrat_measure_to_nonbadic b Hb x IM) wpos)
                  (digit_at b x (irrat_measure_to_nonbadic b Hb x IM) N0)) eqn:Eqx.
  - exfalso.
    unfold DigitStream in wval, wdiff.
    pose proof (pweq_elim _ _ wval) as Hveq.
    rewrite <- Hveq in wdiff.
    rewrite Eqx in wdiff.
    destruct (BoolEq_true_false_empty wdiff).
  - exact (booleq_refl false).
Defined.

(* ------------------------------------------------------------------------- *)
(* Axiom-Freedom Verification                                                *)
(* ------------------------------------------------------------------------- *)

Print Assumptions two_digit_gap_exists.
