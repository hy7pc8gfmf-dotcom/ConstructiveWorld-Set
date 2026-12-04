(* ========================================================================= *)
(* Module   : u5c_ln2_s5d_shape                                            *)
(* Mission. Instance shaping for the two residual observables of the ln2   *)
(*      supply chain. The canonical instance pair is pinned explicitly:    *)
(*      A'_n := Lambda_n * 2^(n+1) * qt_n with Lambda_n := lcm(1..n)       *)
(*      (HansonLcm fold) and qt_n := bk_Qn_qtilde; B'_n := Lambda_n *      *)
(*      2^(n+1) * bv_p n on the Q face. Three contents: the instance       *)
(*      definitions; the positivity leg 0 < |A'_n| recast at the rescaled  *)
(*      A-face (plain and Qabs forms); two exact pins at n = 3, the        *)
(*      positive pin B'_3 = 4192 after the Lambda clearing and the         *)
(*      negative pin that 16 * bv_p 3 equals no integer z (the             *)
(*      B-integrality obstruction forcing the rescaled path).              *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp, HansonLcm,    *)
(*      BeukersLists, BeukersVariant, u5c_ln2_gap2_bridge,                 *)
(*      u5c_ln2_s5c_supply; Stdlib QArith.QArith, QArith.Qabs,             *)
(*      ZArith.ZArith, Arith.Arith, Lia, Setoid, Qfield.                   *)
(* References. BeukersVariant bv_p3_anchor (n = 3 numerator register);     *)
(*      u5c_ln2_s5c_supply s5c_canA_pos (positivity-leg face);             *)
(*      u5c_ln2_gap2_bridge (QeqT transfer face).                          *)
(* Constructivity. Every statement face is Set-valued: equality and order  *)
(*      sit on the decidable carriers QeqT/QltT (bool reflection in        *)
(*      S02_CauchyComplete) and NatLe (S01_BaseRing); the negative pin     *)
(*      ends in Empty_set. No sigT carrier embeds a Prop component. Zero   *)
(*      Prop statements, zero axioms, zero admits; every face ends         *)
(*      transparent (Defined), so no Qed is used anywhere. vm_compute is   *)
(*      confined to the two concrete n = 3 value pins; constructive Prop   *)
(*      derivations occur only inside proof bodies.                        *)
(* Build. rocq c -native-compiler no -q -Q <tree root> ""                  *)
(*      u5c_ln2_s5d_shape.v                                                *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import HansonLcm.
Require Import BeukersLists.
Require Import BeukersVariant.
Require Import u5c_ln2_gap2_bridge.
Require Import u5c_ln2_s5c_supply.
From Stdlib Require Import QArith.QArith QArith.Qabs ZArith.ZArith
  Arith.Arith.
From Stdlib Require Import Lia Setoid Qfield.

Open Scope nat_scope.

(* ============================================================ *)
(* Section 0. Instance definitions: the Lambda-cleared pair.                  *)
(* ============================================================ *)

(* Lambda_n := lcm(1..n), the HansonLcm folded carrier. *)
Definition s5d_lam (n : nat) : nat := hl_lcm_upto n.

(* Lambda_n >= 1 as a decidable Set-order face: n = 0 gives the empty
   product 1; the step is the lcm nonzero criterion Nat.lcm_eq_0. *)
Lemma s5d_lam_ge1 : forall n : nat, NatLe 1 (s5d_lam n).
Proof.
  intro n. apply NatLe_lift.
  unfold s5d_lam. induction n as [| m IH].
  - cbn [hl_lcm_upto]. lia.
  - cbn [hl_lcm_upto].
    assert (Hne : (Nat.lcm (hl_lcm_upto m) (Datatypes.S m) <> 0)%nat).
    { rewrite Nat.lcm_eq_0. lia. }
    lia.
Defined.

(* Canonical rescaled numerator A'_n := Lambda_n * 2^(n+1) * qt_n. *)
Definition s5d_lna (n : nat) : Z :=
  Z.of_nat (s5d_lam n * (2 ^ Datatypes.S n * bk_Qn_qtilde n)).

(* Rescaled companion B'_n := Lambda_n * 2^(n+1) * bv_p n on the Q face. *)
Definition s5d_bq (n : nat) : Q :=
  ((Z.of_nat (s5d_lam n * 2 ^ Datatypes.S n)) # 1)%Q * bv_p n.

(* ============================================================ *)
(* Section 1. The positivity leg 0 < |A'_n| at the rescaled face.            *)
(* ============================================================ *)

Theorem s5d_canA_pos : forall n : nat, QltT 0 ((s5d_lna n) # 1)%Q.
Proof.
  intro n. apply Qlt_to_QltT. unfold Qlt, s5d_lna. cbn [Qnum Qden].
  pose proof (NatLe_drop (3 ^ n) (bk_Qn_qtilde n) (bk_Qn_ge_3pow_nat n)) as H1.
  assert (H2 : (1 <= 3)%nat) by lia.
  pose proof (s5c_pow_ge1 3 n H2) as H3.
  assert (H4 : (1 <= 2)%nat) by lia.
  pose proof (s5c_pow_ge1 2 (Datatypes.S n) H4) as H5.
  pose proof (NatLe_drop 1 (s5d_lam n) (s5d_lam_ge1 n)) as H6.
  assert (Hq : (0 < bk_Qn_qtilde n)%nat) by lia.
  assert (Hp : (0 < 2 ^ Datatypes.S n)%nat) by lia.
  assert (HL : (0 < s5d_lam n)%nat) by lia.
  assert (Hi : (0 < 2 ^ Datatypes.S n * bk_Qn_qtilde n)%nat) by nia.
  assert (Hz : (Z.of_nat 0
                < Z.of_nat (s5d_lam n * (2 ^ Datatypes.S n * bk_Qn_qtilde n)))%Z)
    by (apply Nat2Z.inj_lt; nia).
  lia.
Defined.

(* The Qabs form of the same leg. *)
Theorem s5d_canA_abs_pos : forall n : nat, QltT 0 (Qabs ((s5d_lna n) # 1)%Q).
Proof. intro n. apply s5c_abs_posT. apply s5d_canA_pos. Defined.

(* ============================================================ *)
(* Section 2. Two exact pins at n = 3 (B-integrality obstruction).           *)
(* ============================================================ *)

(* Positive pin: after the Lambda clearing, B'_3 = 6 * 2^4 * (131/3)
   = 4192 holds as an exact Q equality. *)
Theorem s5d_runalive_bq3 : QeqT (s5d_bq 3) ((4192 # 1)%Q).
Proof.
  unfold s5d_bq.
  apply (gap2_qeqT_trans _ (bv_p 3 * ((Z.of_nat (s5d_lam 3 * 2 ^ 4)) # 1))%Q).
  - apply qeq_imp_qeqT. ring.
  - apply (gap2_qeqT_trans _ (((131 # 3)%Q) * ((Z.of_nat (s5d_lam 3 * 2 ^ 4)) # 1))%Q).
    + apply (s5c_qeqT_mult_r ((Z.of_nat (s5d_lam 3 * 2 ^ 4)) # 1)%Q).
      exact bv_p3_anchor.
    + apply qeq_imp_qeqT. vm_compute. reflexivity.
Defined.

(* Negative pin: the unscaled companion 16 * bv_p 3 = 2096/3 equals no
   companion of an integer z, so the squeezed forcing cannot carry a Z
   B-companion at n = 3; the carrier of the refutation is Empty_set. *)
Theorem s5d_obs_b3_nonZ : forall z : Z,
  QeqT ((16 # 1)%Q * bv_p 3) ((z # 1)%Q) -> Empty_set.
Proof.
  intros z H.
  assert (Hr : QeqT ((16 # 1)%Q * bv_p 3) (bv_p 3 * (16 # 1))%Q).
  { apply qeq_imp_qeqT. ring. }
  assert (Hm : QeqT (bv_p 3 * (16 # 1))%Q (((131 # 3)%Q) * (16 # 1))).
  { apply (s5c_qeqT_mult_r (16 # 1)). exact bv_p3_anchor. }
  assert (Hf : QeqT (((131 # 3)%Q) * (16 # 1)) ((z # 1)%Q)).
  { apply (gap2_qeqT_trans _ (bv_p 3 * (16 # 1))%Q).
    - apply qeq_imp_qeqT. apply (Qeq_sym _ _ (qeqT_imp_qeq _ _ Hm)).
    - apply (gap2_qeqT_trans _ ((16 # 1)%Q * bv_p 3)).
      + apply qeq_imp_qeqT. apply (Qeq_sym _ _ (qeqT_imp_qeq _ _ Hr)).
      + exact H. }
  pose proof (qeqT_imp_qeq _ _ Hf) as Hq.
  exfalso.
  unfold Qeq in Hq. cbn [Qmult Qnum Qden] in Hq.
  rewrite !Z.mul_1_r in Hq. lia.
Defined.

(* ============================================================ *)
(* Section 3. Extractability and assumption audit.                           *)
(* ============================================================ *)

Separate Extraction s5d_lna s5d_bq.

Print Assumptions s5d_lam.
Print Assumptions s5d_lam_ge1.
Print Assumptions s5d_lna.
Print Assumptions s5d_bq.
Print Assumptions s5d_canA_pos.
Print Assumptions s5d_canA_abs_pos.
Print Assumptions s5d_runalive_bq3.
Print Assumptions s5d_obs_b3_nonZ.
