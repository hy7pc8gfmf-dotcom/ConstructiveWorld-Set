(* ========================================================================= *)
(* Module   : u5c_dm_instance_discharge                                      *)
(* Mission. Unconditional instances of the two conditional bounds of        *)
(*   u5c_dm_escape_window: for every positive b, at the instance index      *)
(*   n0 = (Z.to_nat (Z.pos b) + 3)%nat: the e-remainder bound                *)
(*   QleT' (ir2_e n0) ((1 # (12 * (b * b)))%Q) and the delta bound           *)
(*   QleT' (ir2_delta n0) (Qinv ((Z.of_nat (2 ^ n0)) # 1)), each stated      *)
(*   as a boolean identity carried in Set with its premise discharged at    *)
(*   the instance point.                                                     *)
(* Dependencies. Set modules S01_BaseRing, S02_CauchyComplete, S03_QExp,    *)
(*   SumInvFactEscape, UpReqBanachNormOpp, UpReqIrrationalCriterion,        *)
(*   UpReqSqrt3Irrational, u5c_dm_escape_window; Stdlib QArith, Qabs,       *)
(*   ZArith, Arith, Bool, Lia, Setoid, Morphisms, Qfield.                   *)
(* References. u5c_dm_escape_window: dmew_e_bnd, dmew_delta_pow_inv,        *)
(*   dmew_Qinv_1p; factorial remainder estimates for e.                     *)
(* Constructivity. All conclusions live in Set; proofs are constructive,    *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.     *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" u5c_dm_instance_discharge.v *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import SumInvFactEscape.
Require Import UpReqBanachNormOpp.
Require Import UpReqIrrationalCriterion.
Require Import UpReqSqrt3Irrational.
Require Import u5c_dm_escape_window.
From Stdlib Require Import QArith.QArith QArith.Qabs ZArith.ZArith
  Arith.Arith Bool.Bool.
From Stdlib Require Import Lia Setoid Morphisms Qfield.

(* ============================ *)
(* Section 1. Unconditional instance of dmew_e_bnd. *)
(* The original premise (Z.to_nat (Z.pos b) + 3 <= n) is discharged at *)
(* the instance point n := (Z.to_nat (Z.pos b) + 3)%nat by Nat.le_refl. *)
(* ============================ *)

Lemma dmew_e_bnd' : forall b : positive,
  QleT' (ir2_e (Z.to_nat (Z.pos b) + 3)%nat) ((1 # (12 * (b * b)))%Q).
Proof.
  intro b.
  assert (Hq12 : Qinv ((12 * (Z.pos b * Z.pos b)) # 1) == (1 # (12 * (b * b)))%Q)
    by (rewrite <- (Pos2Z.inj_mul b b), <- (Pos2Z.inj_mul 12 (b * b));
        apply qeqT_imp_qeq; apply dmew_Qinv_1p).
  pose proof (dmew_e_bnd b (Z.to_nat (Z.pos b) + 3)%nat
                (Nat.le_refl (Z.to_nat (Z.pos b) + 3))) as He.
  (* The Qinv conversion crosses at the Qle level: qeq_imp_qeqT lifts the *)
  (* Qeq identity to QeqT, qeq_le carries it to QleT', and QleT'_to_Qle *)
  (* lands it back at Qle for Qle_trans. *)
  pose proof (QleT'_to_Qle _ _ He) as Hel.
  apply Qle_to_QleT'.
  apply (Qle_trans _ (Qinv ((12 * (Z.pos b * Z.pos b)) # 1))).
  - exact Hel.
  - exact (QleT'_to_Qle _ _ (qeq_le _ _ (qeq_imp_qeqT _ _ Hq12))).
Defined.

(* ============================ *)
(* Section 2. Unconditional instance of dmew_delta_pow_inv. *)
(* The original premise (1 <= n)%nat is mathematically necessary: at *)
(* n = 0 the bound reads ir2_delta 0 = 2 > 1 = 2 ^ 0 and fails. At the *)
(* instance point n0 = (Z.to_nat (Z.pos b) + 3)%nat >= 4 the premise *)
(* follows numerically from Z.to_nat (Z.pos b) >= 1, so the stated *)
(* conclusion is unconditional. *)
(* ============================ *)

Lemma dmew_delta_pow_inv' : forall b : positive,
  QleT' (ir2_delta (Z.to_nat (Z.pos b) + 3)%nat)
        (Qinv ((Z.of_nat (2 ^ (Z.to_nat (Z.pos b) + 3)%nat)) # 1)).
Proof.
  intro b.
  assert (Hb0 : (0 < Z.pos b)%Z) by apply Pos2Z.is_pos.
  assert (Hn1 : (1 <= Z.to_nat (Z.pos b))%nat).
  { destruct (Z.to_nat (Z.pos b)) as [|t] eqn:Et; [ | lia].
    exfalso. pose proof (Z2Nat.id (Z.pos b) (Z.lt_le_incl 0 (Z.pos b) Hb0)) as Hz.
    rewrite Et in Hz. cbn [Z.of_nat] in Hz. discriminate. }
  (* dmew_delta_pow_inv is already stated with a QleT' conclusion, so no *)
  (* ascent conversion is needed; the lemma is instantiated directly. *)
  apply (dmew_delta_pow_inv (Z.to_nat (Z.pos b) + 3)%nat). lia.
Defined.

Print Assumptions dmew_e_bnd'.
Print Assumptions dmew_delta_pow_inv'.
