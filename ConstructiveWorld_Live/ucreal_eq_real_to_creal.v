(* ================================================================== *)
(* ucreal_eq_real_to_creal.v - real_eq transport to stdlib CRealEq.   *)
(* Mission. Transport real_eq of the library constructive reals       *)
(*   (cross approximation at all depths) to stdlib CReal equality:    *)
(*   fix the sample depth j=|n|, both converted sequence values sit   *)
(*   in the stable tail chosen by the monotone modulus envelope       *)
(*   ucreal_mod, real_eq supplies arbitrary-precision cross bounds,   *)
(*   and the pointwise absolute value criterion CRealEq_diff          *)
(*   reassembles CRealEq in one step.                                 *)
(* Dependencies. Stdlib QArith, Qpower, Qabs, ZArith, Lia, Lqa and    *)
(*   ConstructiveCauchyReals (CRealEq_diff definition face); in-tree  *)
(*   S01_BaseRing, S02_CauchyComplete (real_eq/real_eq_sym, QltT and  *)
(*   QleT' Set carriers) and ucreal_bridge (ucreal_of_real,           *)
(*   ucreal_mod_spec, power family).                                  *)
(* References. Stdlib.Reals.Cauchy.ConstructiveCauchyReals.           *)
(* Constructivity. Zero axioms, zero admissions, zero classical       *)
(*   logic. J8 statement-face note: the two auxiliary Lemma           *)
(*   conclusions are rewritten from the Prop face (<=)%Q to the Set   *)
(*   carrier QleT' (Id (Qle_bool _ _) true), and the Theorem          *)
(*   conclusion is likewise rewritten from the stdlib Prop face       *)
(*   CRealEq (= (CRealLe y x) /\ (CRealLe x y)) to the Set carrier    *)
(*   forall n : Z, QleT' (Qabs (seq _ n - seq _ n)) (2 * 2 ^ n)%Q:    *)
(*   that pointwise bound is exactly the definitional unfolding of    *)
(*   CRealEq given by the stdlib iff CRealEq_diff                    *)
(*   (ConstructiveCauchyReals), so the Set-face statement is          *)
(*   semantics-conserving and CRealEq stays available at the premise  *)
(*   face; proof bodies adapt through the QleT'_to_Qle /              *)
(*   Qle_to_QleT' bridges.                                            *)
(* Build. coqc -native-compiler no -q -Q . "" ucreal_eq_real_to_creal.v *)
(* ================================================================== *)

From Stdlib Require Import QArith.
From Stdlib Require Import Qpower.
From Stdlib Require Import Qabs.
From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From Stdlib Require Import Lqa.
From Stdlib Require Import ConstructiveCauchyReals.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import ucreal_bridge.

(* ================================================================== *)
(* Section 1. One-sided pointwise bound from real_eq.                 *)
(* ================================================================== *)

Lemma ucreal_eq_one_sided_le :
  forall X Y : Real, real_eq X Y ->
    forall n : Z,
      QleT' (seq (ucreal_of_real X) n - seq (ucreal_of_real Y) n)
            ((2 * 2 ^ n)%Q).
Proof.
  intros X Y Heq n.
  apply Qle_to_QleT'.
  destruct X as [ux cx]. destruct Y as [uy cy].
  assert (Hsx : forall n0 : Z,
            seq (ucreal_of_real (existT (fun u : Qseq => cauchy u) ux cx)) n0
            = ux (ucreal_mod ux cx (Z.to_nat (Z.abs n0))))
    by (intros; reflexivity).
  assert (Hsy : forall n0 : Z,
            seq (ucreal_of_real (existT (fun u : Qseq => cauchy u) uy cy)) n0
            = uy (ucreal_mod uy cy (Z.to_nat (Z.abs n0))))
    by (intros; reflexivity).
  rewrite (Hsx n), (Hsy n).
  remember (Z.to_nat (Z.abs n)) as j eqn:Hjdef.
  set (mx := ucreal_mod ux cx j) in *.
  set (my := ucreal_mod uy cy j) in *.
  destruct (Qlt_le_dec (2 * 2 ^ n) (ux mx - uy my)%Q) as [Hgt | Hdone].
  - (* strictly above the threshold: contradiction by epsilon squeeze *)
    exfalso.
    assert (Hdelta : (0 < (ux mx - uy my) - 2 * 2 ^ n)%Q) by lra.
    assert (Hposq : QltT 0 (((ux mx - uy my) - 2 * 2 ^ n) * (1 # 4))%Q).
    { apply Qlt_to_QltT. lra. }
    destruct (Heq _ Hposq) as [N3 HN3].
    cbn [projT1] in HN3.
    set (m := Nat.max (Nat.max mx my) N3).
    assert (Hmxm : (mx <= m)%nat) by lia.
    assert (Hmym : (my <= m)%nat) by lia.
    assert (HNm : (N3 <= m)%nat) by lia.
    pose proof (ucreal_mod_spec ux cx j mx m (Nat.le_refl _) Hmxm) as Htx.
    pose proof (ucreal_mod_spec uy cy j my m (Nat.le_refl _) Hmym) as Hty.
    pose proof (HN3 m (NatLe_lift _ _ HNm)) as Hxy.
    apply QltT_to_Qlt in Htx. apply Qabs_Qlt_condition in Htx.
    destruct Htx as [Htx1 Htx2].
    apply QltT_to_Qlt in Hty. apply Qabs_Qlt_condition in Hty.
    destruct Hty as [Hty1 Hty2].
    apply QltT_to_Qlt in Hxy. apply Qabs_Qlt_condition in Hxy.
    destruct Hxy as [Hxy1 Hxy2].
    assert (Hepsj : (ucreal_eps j <= 2 ^ n)%Q).
    { assert (HjZ : Z.of_nat j = Z.abs n).
      { rewrite Hjdef. apply Z2Nat.id. apply Z.abs_nonneg. }
      assert (Hpowpos : (0 < 2 ^ n)%Q)
        by (apply Qpower_0_lt; unfold Qlt, Qnum, Qden; lia).
      pose proof (Qeq_sym _ _ (ucreal_pow2_neg_eq j)) as Hleft.
      rewrite HjZ in Hleft.
      destruct (Z_le_gt_dec 0 n) as [Hn | Hn].
      - assert (Habsn : Z.abs n = n) by (apply Z.abs_eq; lia).
        rewrite Habsn in Hleft.
        assert (Hmid : (2 ^ Z.opp n <= 2 ^ n)%Q)
          by (apply ucreal_pow2_le_mono; lia).
        lra.
      - assert (Habsn : Z.abs n = Z.opp n) by (apply Z.abs_neq; lia).
        rewrite Habsn in Hleft.
        rewrite Z.opp_involutive in Hleft.
        lra. }
    lra.
  - exact Hdone.
Qed.

(* ================================================================== *)
(* Section 2. Absolute-value pointwise bound (both signs).            *)
(* ================================================================== *)

Lemma ucreal_eq_pointwise_abs_le :
  forall X Y : Real, real_eq X Y ->
    forall n : Z,
      QleT' (Qabs (seq (ucreal_of_real X) n - seq (ucreal_of_real Y) n))
            ((2 * 2 ^ n)%Q).
Proof.
  intros X Y Heq n.
  apply Qle_to_QleT'.
  apply Qabs_Qle_condition. split.
  - pose proof (ucreal_eq_one_sided_le Y X (real_eq_sym X Y Heq) n) as H.
    apply QleT'_to_Qle in H. lra.
  - exact (QleT'_to_Qle _ _ (ucreal_eq_one_sided_le X Y Heq n)).
Qed.

(* ================================================================== *)
(* Section 3. The equality transport theorem.                         *)
(* ================================================================== *)

Theorem ucreal_eq_real_to_creal :
  forall X Y : Real, real_eq X Y ->
    forall n : Z,
      QleT' (Qabs (seq (ucreal_of_real X) n - seq (ucreal_of_real Y) n))
            ((2 * 2 ^ n)%Q).
Proof.
  intros X Y Heq n.
  exact (ucreal_eq_pointwise_abs_le X Y Heq n).
Qed.

(* ================================================================== *)
(* Section 4. Verification probes.                                    *)
(* ================================================================== *)

Print Assumptions ucreal_eq_one_sided_le.
Print Assumptions ucreal_eq_pointwise_abs_le.
Print Assumptions ucreal_eq_real_to_creal.

From Stdlib Require Import Extraction.
Extraction "ucreal_eq_real_to_creal_extract.ml" ucreal_of_real.
