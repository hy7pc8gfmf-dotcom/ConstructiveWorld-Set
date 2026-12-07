(* ========================================================================= *)
(* Module   : abl_R2Bishop_unfinished_01                                     *)
(* Mission. Closes the two open items annotated in the header of             *)
(*   R2BishopLogSel.v. First, rb_le_b_mult_r: right multiplication by a      *)
(*   nonnegative real preserves the Bishop order real_le_b. Second,          *)
(*   rb_valid_up: rb_valid_at is upward closed along the exponent lattice,   *)
(*   so a valid station at exponent j stays valid at every j'' >= j.         *)
(* Dependencies. S01_BaseRing through S15_TailFEPUp, UpRealLeB,              *)
(*   UpRealLeB2, G07_KLWall, KLWallClosed, R2BishopLogSel;                   *)
(*   Stdlib Extraction.                                                      *)
(* References. R2BishopLogSel.v, lines 303 to 310, self-annotated open-item  *)
(*   route.                                                                  *)
(* Constructivity. All conclusions live in Set (real_lt, real_le,            *)
(*   real_le_b, sigT); proofs are constructive, ending Defined; zero         *)
(*   axioms, zero admits, no classical extensions.                           *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""                *)
(*   abl_R2Bishop_unfinished_01.v                                            *)
(* ========================================================================= *)

From Stdlib Require Import Extraction.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S04_RealExpLogConv.
Require Import S05_AlignmentGRPO.
Require Import S06_DiffSamplingGibbs.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import S09_EntropyReal.
Require Import S10_KVQuantTrig.
Require Import S11_TP3B5.
Require Import S12_B5RecycleSF.
Require Import S13_NLiveAudit.
Require Import S14_B5BatchBlock.
Require Import S15_TailFEPUp.
Require Import UpRealLeB.
Require Import UpRealLeB2.
Require Import G07_KLWall.
Require Import KLWallClosed.
Require Import R2BishopLogSel.

Open Scope nat_scope.

(* ======================================================================== *)
(* Section 1. rb_le_b_mult_r: right multiplication preserves real_le_b.     *)
(*   The premise real_le real_zero c (a Set-level Or) splits in two.        *)
(*   Strict branch: the gap witness is e' := eps * real_inv_pos c, whose    *)
(*   positivity comes from the real_mult_positive chain;                    *)
(*   real_mult_lt_compat performs the right multiplication,                 *)
(*   rb_mult_plus_distr_r redistributes, and klst_r_pqx_eq_q rewrites       *)
(*   c * (eps * cinv) == eps, closed by real_mult_comm.                     *)
(*   Equality branch: c == 0 zeroes both sides through                      *)
(*   real_eq_mult_compat and rb_mult_zero_r; real_eq_lt_lt then transports  *)
(*   real_lt_plus_r_zero along y*c == 0 to give 0 < y*c + eps.              *)
(* ======================================================================== *)

Lemma rb_le_b_mult_r : forall (x y c : Real),
  real_le_b x y -> real_le real_zero c ->
  real_le_b (real_mult x c) (real_mult y c).
Proof.
  intros x y c Hxy Hc.
  unfold real_le_b in Hxy. unfold real_le_b.
  intros eps Heps.
  destruct Hc as [Hcpos | Hceq].
  - (* strict branch: 0 < c *)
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
  - (* equality branch: c == 0 *)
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

(* ======================================================================== *)
(* Section 2. rb_valid_up: validity of a klc station is upward closed.      *)
(*   klc_closed_powb_mono gives (1 - kappa)^(j'') <=_B (1 - kappa)^j over   *)
(*   the full range 0 <= kappa <= 1 (no ordering decision needed);          *)
(*   rb_le_b_mult_r multiplies through by TV0 and real_le_b_trans chains    *)
(*   the validity station from exponent j up to j''.                        *)
(*   rb_valid_at packages the bound as a Set-carried statement.             *)
(* ======================================================================== *)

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

(* ======================================================================== *)
(* Section 3. Audit: the extracted OCaml must carry Obj.magic count 0, and  *)
(*   every statement must be closed under the global context.               *)
(* ======================================================================== *)

Extraction "abl_R2Bishop_unfinished_01_G3.ml" rb_le_b_mult_r rb_valid_up.

Print Assumptions rb_le_b_mult_r.
Print Assumptions rb_valid_up.
