(* ========================================================================= *)
(* Module   : u5c_dm_instance_discharge                                     *)
(* Mission. Unconditional instance forms of the two premise-carrying        *)
(*            escape-window bounds at the canonical instance point          *)
(*            n0 := den(b) + 3 = Z.to_nat (Z.pos b) + 3, b : positive:      *)
(*            (1) dmew_e_bnd' : ir2_e (n0) <= 1 / (12 * b^2) - the side     *)
(*            condition n0 <= n of the library lemma dmew_e_bnd closes by   *)
(*            reflexivity at n := n0; (2) dmew_delta_pow_inv' :             *)
(*            ir2_delta (n0) <= 1 / 2^n0 - its side condition 1 <= n is     *)
(*            met numerically at this point (n0 >= 4 from 0 < Z.pos b).    *)
(* Dependencies. u5c_dm_escape_window (dmew_e_bnd, dmew_delta_pow_inv,      *)
(*            dmew_Qinv_1p); S02_CauchyComplete (QleT', QeqT,               *)
(*            qleT'_trans, qeq_leT'); S01_BaseRing, S03_QExp,               *)
(*            SumInvFactEscape, UpReqBanachNormOpp,                         *)
(*            UpReqIrrationalCriterion, UpReqSqrt3Irrational (ir2_e,        *)
(*            ir2_delta); Stdlib QArith, Qabs, ZArith, Arith, Bool, Lia,    *)
(*            Setoid, Morphisms, Qfield.                                    *)
(* References. u5c_dm_escape_window.v :130 (dmew_delta_pow_inv), :148       *)
(*            (dmew_e_bnd), :178 (dmew_Qinv_1p).                            *)
(* Constructivity. Both conclusions are Set-carried (QleT' x y is by        *)
(*            declaration a Set face); both lemmas end in Defined so the    *)
(*            constructive proof terms stay transparent; zero axioms,       *)
(*            zero global hypotheses, zero classical steps. Honest          *)
(*            interface: bare Z.to_nat b lacks the positive coercion, so    *)
(*            the faces state Z.to_nat (Z.pos b) (library precedent);       *)
(*            the (1 <= n) premise of dmew_delta_pow_inv is mathematically  *)
(*            necessary (at n = 0, delta(0) = 2 > 1), met by derivation.    *)
(* Build. rocq c -native-compiler no -q -Q <this directory> ""              *)
(*            u5c_dm_instance_discharge.v (single shot).                    *)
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

(* ============================================================ *)
(* Face one: the e bound at the instance point, unconditionally:          *)
(*   dmew_e_bnd holds for every n with n >= den(b)+3, and n := den(b)+3   *)
(*   satisfies this side condition by reflexivity.                        *)
(* ============================================================ *)

Lemma dmew_e_bnd' : forall b : positive,
  QleT' (ir2_e (Z.to_nat (Z.pos b) + 3)%nat) ((1 # (12 * (b * b)))%Q).
Proof.
  intro b.
  (* Fold the library numerator Qinv (12 * (Z.pos b * Z.pos b) # 1) into
     positive-denominator form 1 # (12 * b * b): rewrite the two positive
     products through the multiplicative injection on Z.pos, then let
     dmew_Qinv_1p close the resulting QeqT face. *)
  assert (Hq12T :
      QeqT (Qinv ((12 * (Z.pos b * Z.pos b)) # 1)) (1 # (12 * (b * b)))%Q)
    by (rewrite <- (Pos2Z.inj_mul b b), <- (Pos2Z.inj_mul 12 (b * b));
        apply dmew_Qinv_1p).
  pose proof (dmew_e_bnd b (Z.to_nat (Z.pos b) + 3)%nat
                (Nat.le_refl (Z.to_nat (Z.pos b) + 3))) as He.
  exact (qleT'_trans (ir2_e (Z.to_nat (Z.pos b) + 3)%nat)
                     (Qinv ((12 * (Z.pos b * Z.pos b)) # 1))
                     ((1 # (12 * (b * b)))%Q)
                     He (qeq_leT' _ _ Hq12T)).
Defined.

(* ============================================================ *)
(* Face two: the delta bound at the instance point, unconditionally:      *)
(*   dmew_delta_pow_inv carries the mathematically necessary premise      *)
(*   (1 <= n) (at n = 0 the claim delta(0) = 2 <= 1/2^0 = 1 is false).    *)
(*   At n := den(b)+3 >= 4 the premise holds outright: Z.to_nat of a      *)
(*   positive is at least 1, by constructor reduction against Z2Nat.id.   *)
(* ============================================================ *)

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
  apply (dmew_delta_pow_inv (Z.to_nat (Z.pos b) + 3)%nat). lia.
Defined.

(* Assumption audit: each face of this module, one line each. *)

Print Assumptions dmew_e_bnd'.
Print Assumptions dmew_delta_pow_inv'.
