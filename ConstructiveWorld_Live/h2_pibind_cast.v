(* ========================================================================= *)
(* Mission.        Pi-bind numeric discharge leaf (H2 slot, E2): the         *)
(*                 explicit-(K0, delta) agreement between the BBP partial    *)
(*                 face bbp_B and the pi-scale Machin face pi_part, with     *)
(*                 the premise of the certified conditional-agreement face   *)
(*                 re-pointed from pi4_part to pi_part (E1 erratum face)     *)
(*                 and discharged at K0 = 25 by exact rational computation.  *)
(*                 Signature conserved against the h2_pibind system face:    *)
(*                 |bbp_B K0 - pi_part K0| <= delta at explicit (K0, delta). *)
(* Dependencies.   Rocq Stdlib (Bool, PeanoNat, NArith, ZArith, QArith,      *)
(*                 Qabs, Qminmax, Lia, Lqa), C0_SetOrderQ, pn3_atan_series,  *)
(*                 pn3_bbp_formula.                                          *)
(* References.     Bailey-Borwein-Plouffe, Math. Comp. 66, 903-913;          *)
(*                 H2 engineering surface rows E1-E2 (sd2-h2-gate);          *)
(*                 NT-8 (cast) discharge-leaf row of the fw obligation       *)
(*                 ledger.                                                   *)
(* Constructivity. Zero axioms, zero Prop statements or fields, pure Set     *)
(*                 order carriers (QleS/QeqS), proofs end Defined.           *)
(* Build.          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q . "" h2_pibind_cast.v                                  *)
(* ========================================================================= *)

Require Import C0_SetOrderQ pn3_atan_series pn3_bbp_formula.
From Stdlib Require Import Bool PeanoNat NArith ZArith QArith Qabs Qminmax Lia Lqa.

Open Scope Q_scope.

(* Delta face at the discharge cutoff: both width terms are certified       *)
(* Definition faces (pn3_bbp_formula bbp_width, pn3_atan_series pi_width).  *)
Definition h2_pibind_delta (K0 : nat) : Q := bbp_width K0 + pi_width K0.

(* The re-pointed conditional agreement: the certified proof shape of       *)
(* bbp_pi4_conditional_agreement (pn3_bbp_formula.v:939-972) with the       *)
(* paired premise face moved from pi4_part to pi_part, so the premise       *)
(* becomes a true pi-scale statement that the numeric core can discharge.   *)
Theorem h2_pibind_agreement_cond : forall (K0 : nat) (eps : Q),
  QleS (bbp_width K0 + Qabs (bbp_B K0 - pi_part K0)) eps ->
  forall K1 : nat, (K0 <= K1)%nat -> QleS (Qabs (bbp_B K1 - pi_part K0)) eps.
Proof.
  intros K0 eps Hp K1 HK.
  assert (HT : QleS (Qabs (bbp_B K1 - bbp_B K0)) (bbp_width K0))
    by (apply bbp_B_tail; exact HK).
  apply qleS_intro.
  apply (Qle_trans _ (Qabs (bbp_B K1 - bbp_B K0) + Qabs (bbp_B K0 - pi_part K0))).
  - destruct (qabs_split (bbp_B K1 - pi_part K0)) as [[Hd1 Hd2]|[Hd1 Hd2]].
    + rewrite (qeqS_imp _ _ Hd2).
      pose proof (qleS_imp _ _ (qabs_ge_self (bbp_B K1 - bbp_B K0))) as G1.
      pose proof (qleS_imp _ _ (qabs_ge_self (bbp_B K0 - pi_part K0))) as G2.
      pose proof (qleS_imp _ _ HT) as HT'.
      pose proof (qleS_imp _ _ Hp) as Hp'.
      lra.
    + rewrite (qeqS_imp _ _ Hd2).
      pose proof (qleS_imp _ _ (qabs_ge_opp (bbp_B K1 - bbp_B K0))) as G1.
      pose proof (qleS_imp _ _ (qabs_ge_opp (bbp_B K0 - pi_part K0))) as G2.
      pose proof (qleS_imp _ _ HT) as HT'.
      pose proof (qleS_imp _ _ Hp) as Hp'.
      lra.
  - pose proof (qleS_imp _ _
          (Qabs_triangle_S (bbp_B K1 - bbp_B K0) (bbp_B K0 - pi_part K0))) as T1.
    pose proof (qleS_imp _ _ HT) as HT'.
    pose proof (qleS_imp _ _ Hp) as Hp'.
    lra.
Defined.

(* The numeric discharge at the explicit cutoff K0 = 25: both sides are     *)
(* certified computable faces, the bound is decided by exact rational       *)
(* evaluation (pre-verified by exact Fraction arithmetic, zero float).      *)
Lemma h2_pibind_core_bool :
  BoolEq (Qle_bool (Qabs (bbp_B 25 - pi_part 25)) (h2_pibind_delta 25)) true.
Proof.
  unfold h2_pibind_delta. vm_compute. reflexivity.
Defined.

Theorem h2_pibind_core :
  QleS (Qabs (bbp_B 25 - pi_part 25)) (h2_pibind_delta 25).
Proof.
  exact (h2_pibind_core_bool).
Defined.

(* The discharged agreement face: the pi-scale premise of the certified     *)
(* conditional shape is closed at the explicit (K0, eps) instance with      *)
(* eps = bbp_width 25 + delta (the core face lifted by one width term,      *)
(* the triangle step), so the agreement holds unconditionally for every     *)
(* later BBP cutoff.                                                        *)
Theorem h2_pibind_discharged : forall K1 : nat, (25 <= K1)%nat ->
  QleS (Qabs (bbp_B K1 - pi_part 25)) (bbp_width 25 + h2_pibind_delta 25).
Proof.
  intros K1 HK.
  apply (h2_pibind_agreement_cond 25).
  - pose proof (qleS_imp _ _ h2_pibind_core) as Qcore.
    apply qleS_intro. unfold h2_pibind_delta in Qcore |- *. lra.
  - exact HK.
Defined.

Print Assumptions h2_pibind_agreement_cond.
Print Assumptions h2_pibind_core.
Print Assumptions h2_pibind_discharged.
