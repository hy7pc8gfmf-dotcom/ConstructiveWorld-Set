(* ========================================================================= *)
(* Module   : UpReqBishopLedger1                                            *)
(* Mission. Three Bishop-order units over the constructive real line Real,  *)
(*   where x <=_B y means real_le_b x y (x < y + eps for every modulus      *)
(*   eps > 0): right multiplication by c >= 0 preserves <=_B                *)
(*   (rb_le_b_mult_r); a gain value (1 - kappa)^k * TV0 meeting the         *)
(*   budget at one level meets it at every later level (rb_valid_at,        *)
(*   rb_valid_up); and mix_k_select_bishop_full, the k-selection Bishop     *)
(*   theorem closed without explicit premises via qarch_site.               *)
(* Dependencies. S01_BaseRing (NatLe); S02_CauchyComplete (Real, Set        *)
(*   order/equality faces, transports); S03_QExp (real_inv_pos);            *)
(*   S07_RealSetoidExpLog (real_mult_lt_compat, real_mult_positive,         *)
(*   Setoid eq compat); UpRealLeB (real_le_b, real_lt_plus_r_zero);         *)
(*   UpRealLeB2 (real_le_b_trans); G07_KLWall (klst_r_pqx_eq_q,             *)
(*   powb_pow); KLWallClosed (klc_closed_powb_mono); R2BishopLogSel         *)
(*   (rb_delta0, rb_gval, mix_k_select_bishop); UpReqQArchSite              *)
(*   (qarch_site).                                                          *)
(* References. R2BishopLogSel.v:295 (rb_delta0, rb_gval) and :388           *)
(*   (mix_k_select_bishop); KLWallClosed.v:412; UpReqQArchSite.v:52.        *)
(* Constructivity. Statement faces are zero-Prop: real_lt is a sigT over    *)
(*   a rational slot holding QltT (the landed mirror form), real_le the     *)
(*   Set-level Or of real_lt and real_eq, real_le_b a Set-level eps         *)
(*   quantification, NatLe Id over Nat.leb; the main sigT conclusion        *)
(*   carries only Set components; proofs destructure only these Set         *)
(*   inductives; all units close Defined, zero Qed, zero axioms;            *)
(*   extractable face = annotated mix_k_select_bishop_level (nat).          *)
(* Build. rocq c -native-compiler no -q -Q <tree root> ""                   *)
(*   UpReqBishopLedger1.v (single shot, this directory as workdir).         *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
Require Import UpRealLeB.
Require Import UpRealLeB2.
Require Import G07_KLWall.
Require Import KLWallClosed.
Require Import R2BishopLogSel.
Require Import UpReqQArchSite.

Open Scope nat_scope.

(* ============================================================ *)
(* Part A: rb_le_b_mult_r -- right multiplication preserves <=_B.            *)
(*   Split on the Set-level sum real_le real_zero c. Strict branch: the      *)
(*   modulus eps is rescaled to eps * c^{-1} (positivity by the              *)
(*   real_mult_positive chain), then real_mult_lt_compat (right factor) plus *)
(*   rb_mult_plus_distr_r and the ring loop klst_r_pqx_eq_q                  *)
(*   (c * (eps * c^{-1}) == eps via real_mult_comm) reassemble the target.   *)
(*   Zero branch: c == 0 collapses both sides to 0 (real_eq_mult_compat plus *)
(*   rb_mult_zero_r), and 0 < y*c + eps is transported along y*c == 0 by     *)
(*   real_eq_lt_lt from real_lt_plus_r_zero.                                 *)
(* ============================================================ *)

Lemma rb_le_b_mult_r : forall (x y c : Real),
  real_le_b x y -> real_le real_zero c ->
  real_le_b (real_mult x c) (real_mult y c).
Proof.
  intros x y c Hxy Hc.
  unfold real_le_b in Hxy. unfold real_le_b.
  intros eps Heps.
  destruct Hc as [Hcpos | Hceq].
  - (* strict branch: 0 < c; rescale the modulus to eps * c^{-1} *)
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
(* Part B: budget validity at a level, and its upward closure.               *)
(*   klc_closed_powb_mono gives (1 - kappa)^{j''} <=_B (1 - kappa)^j on the  *)
(*   whole strip 0 <= kappa <= 1 (no order case split), then                 *)
(*   rb_le_b_mult_r right-multiplies by TV0 and real_le_b_trans chains to    *)
(*   the budget.                                                             *)
(* ============================================================ *)

(* The level-k gain value (1 - kappa)^k * TV0 meets the budget. *)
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
(* Part C: the k-selection Bishop theorem, closed without explicit premises. *)
(*   mix_k_select_bishop still takes the rational site premise (for every    *)
(*   p, v, b with 0 < p < 1, 0 < v, 0 < b, some exponent j caps p^j * v      *)
(*   under b, in the decidable Set forms QltT / QleT'); qarch_site supplies  *)
(*   exactly that premise, so plain instantiation removes it.                *)
(* ============================================================ *)

Theorem mix_k_select_bishop_full : forall (kappa TV0 budget : Real),
  real_lt real_zero kappa -> real_lt kappa real_one ->
  real_le real_zero TV0 -> real_lt real_zero budget ->
  sigT (fun k : nat => real_le_b (rb_gval kappa TV0 k) budget).
Proof.
  intros kappa TV0 budget Hk0 Hk1 Ha0 Hb0.
  exact (mix_k_select_bishop kappa TV0 budget Hk0 Hk1 Ha0 Hb0 qarch_site).
Defined.

(* Explicitly type-annotated specialization of the main theorem: the choice  *)
(* carrier is reduced to the pure level nat via projT1, so the computed      *)
(* content lives on the nat/Real component layer only.                       *)
Definition mix_k_select_bishop_level (kappa TV0 budget : Real)
  (Hk0 : real_lt real_zero kappa) (Hk1 : real_lt kappa real_one)
  (Ha0 : real_le real_zero TV0) (Hb0 : real_lt real_zero budget) : nat :=
  projT1 (mix_k_select_bishop_full kappa TV0 budget Hk0 Hk1 Ha0 Hb0).

(* ============================================================ *)
(* Assumption audit: each unit of this piece must be closed.                 *)
(* ============================================================ *)

Print Assumptions rb_le_b_mult_r.
Print Assumptions rb_valid_up.
Print Assumptions mix_k_select_bishop_full.
Print Assumptions mix_k_select_bishop_level.
