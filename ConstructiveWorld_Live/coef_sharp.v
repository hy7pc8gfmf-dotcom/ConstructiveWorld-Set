(* ========================================================================= *)
(* coef_sharp.v                                                              *)
(* Mission.  the sharp coefficient identity: 64*k^2*P(k) < 15*D(k) with      *)
(*           difference 5696k^3+7672k^2+2910k+225 (all-positive coeffi-      *)
(*           cients), giving a_k < 15/(64*k^2) on the whole range k >= 1.    *)
(* Dependencies.  C0_SetOrderQ, pn0_carrier_toolbox, pn3_atan_series,        *)
(*           pn_w3_alpha, pn_w3_beta; Stdlib Bool PeanoNat NArith ZArith     *)
(*           QArith Lia.                                                     *)
(* References.  c1-transfer-refine.md sections 2.2 and 3.1; pinned scale     *)
(*           pn10_COMMON_DATA.md section 1.                                  *)
(* Constructivity.  zero assumption imports, Set-carried faces only,         *)
(*                  all proofs end Defined.                                  *)
(* Build.    coqc -native-compiler no -bytecode-compiler yes                 *)
(*           -q -Q <sandbox> "" coef_sharp.v                                 *)
(* ========================================================================= *)
Require Import C0_SetOrderQ pn0_carrier_toolbox pn3_atan_series pn_w3_alpha pn_w3_beta.
From Stdlib Require Import Bool PeanoNat Arith NArith ZArith QArith Lia.
Open Scope Q_scope.

(* Pinned-scale coefficient a_k = P(k)/D(k) (pn10_COMMON_DATA.md s.1);       *)
(* value-equal to the certified carrier c through the 8-fold rescaling.     *)
Definition acoef (k : nat) : Q :=
  natQ (120*k*k + 151*k + 47)
       / natQ ((8*k+1) * (2*k+1) * (8*k+5) * (4*k+3)).

Lemma acoef_den_pos : forall k : nat,
  (1 <= (8*k+1) * (2*k+1) * (8*k+5) * (4*k+3))%nat.
Proof.
  intro k.
  apply tld_nat_pos_mul.
  - apply tld_nat_pos_mul; lia.
  - lia.
Defined.

(* Raw-strict cancellation on the positive right factor.                    *)
Lemma qlt_cancel_r : forall x y z : Q, QltS 0 z -> x * z < y * z -> x < y.
Proof.
  intros x y z Hz Hlt.
  destruct (Qeq_dec x y) as [Heq | Hne].
  - exfalso. rewrite Heq in Hlt.
    apply (Qlt_not_eq (y * z) (y * z) Hlt). apply Qeq_refl.
  - assert (Hle : x <= y).
    { apply qleS_imp.
      apply (qle_mul_cancel_r _ _ z Hz).
      apply qleS_of_le.
      apply (Qlt_le_weak (x * z) (y * z)). exact Hlt. }
    destruct (Qle_lt_or_eq x y Hle) as [Hlt2 | Heq2].
    + exact Hlt2.
    + exfalso. apply Hne. exact Heq2.
Defined.

(* Strict natQ-fraction bridge: cross-product strictness lifts to QltS.     *)
Lemma frac_ltP : forall p q r s : nat, (1 <= q)%nat -> (1 <= s)%nat ->
  (p * s < r * q)%nat -> QltS (natQ p / natQ q) (natQ r / natQ s).
Proof.
  intros p q r s Hq Hs Hlt.
  assert (Hz : (Z.of_nat p * Z.of_nat s < Z.of_nat r * Z.of_nat q)%Z).
  { rewrite <- Nat2Z.inj_mul. rewrite <- Nat2Z.inj_mul.
    apply (proj1 (Nat2Z.inj_lt _ _)). exact Hlt. }
  apply qltS_of_lt.
  change (natQ p / natQ q) with (natQ p * Qinv (natQ q)).
  change (natQ r / natQ s) with (natQ r * Qinv (natQ s)).
  apply (qlt_cancel_r _ _ (natQ q * natQ s)).
  - (* positivity of the right factor *)
    apply qltS_of_lt.
    assert (Hzq : (0 < Z.of_nat q)%Z) by lia.
    assert (Hzs : (0 < Z.of_nat s)%Z) by lia.
    unfold Qlt, Qmult, natQ, inject_Z, Qnum, Qden. simpl.
    assert (Hnq : (0 < q * s)%nat).
    { assert (Hpos : (0 < q)%nat) by lia.
      pose proof (proj1 (Nat.mul_lt_mono_pos_r s 0 q Hs) Hpos) as H1.
      rewrite Nat.mul_0_l in H1. exact H1. }
    rewrite <- Nat2Z.inj_mul. rewrite Z.mul_1_r.
    exact ((proj1 (Nat2Z.inj_lt 0 (q * s))) Hnq).
  - (* scaled inequality, both sides cancelled to the cross product *)
    assert (Ecq : QeqS (natQ q * Qinv (natQ q)) 1).
    { apply qeqS_intro. apply Qmult_inv_r. intro Hzz.
      apply (qlt_neq0 _ (natQ_pos q Hq) Hzz). }
    assert (Ecs : QeqS (natQ s * Qinv (natQ s)) 1).
    { apply qeqS_intro. apply Qmult_inv_r. intro Hzz.
      apply (qlt_neq0 _ (natQ_pos s Hs) Hzz). }
    assert (Ec1 : QeqS ((natQ p * Qinv (natQ q)) * (natQ q * natQ s))
                       (natQ p * natQ s)).
    { apply qeqS_intro.
      assert (Erg : (natQ p * Qinv (natQ q)) * (natQ q * natQ s)
                    == natQ p * ((natQ q * Qinv (natQ q)) * natQ s)) by ring.
      rewrite Erg. rewrite (qeqS_imp _ _ Ecq). ring. }
    assert (Ec2 : QeqS ((natQ r * Qinv (natQ s)) * (natQ q * natQ s))
                       (natQ r * natQ q)).
    { apply qeqS_intro.
      assert (Erg : (natQ r * Qinv (natQ s)) * (natQ q * natQ s)
                    == natQ r * ((natQ s * Qinv (natQ s)) * natQ q)) by ring.
      rewrite Erg. rewrite (qeqS_imp _ _ Ecs). ring. }
    rewrite (qeqS_imp _ _ Ec1). rewrite (qeqS_imp _ _ Ec2).
    unfold Qlt, Qmult, natQ, inject_Z, Qnum, Qden. simpl. lia.
Defined.

Lemma acoef_eq_c : forall k : nat, (1 <= k)%nat -> QeqS (acoef k) (c k).
Proof.
  intros k Hk.
  assert (Hn8 : (8 * ((8*k+1) * (2*k+1) * (8*k+5) * (4*k+3))
                 = (8*k+1)*(8*k+4)*(8*k+5)*(8*k+6))%nat) by ring.
  assert (Hd8 : (960*k*k + 1208*k + 376 = 8 * (120*k*k + 151*k + 47))%nat) by ring.
  apply qeqS_intro. unfold Qdiv, acoef.
  rewrite (qeqS_imp _ _ (tld_c_frac k Hk)). unfold Qdiv.
  rewrite Hd8. rewrite <- Hn8.
  rewrite (qeqS_imp _ _ (tld_natq_mul 8 (120*k*k + 151*k + 47))).
  rewrite (qeqS_imp _ _ (tld_natq_mul 8 ((8*k+1) * (2*k+1) * (8*k+5) * (4*k+3)))).
  rewrite Qinv_mult_distr.
  assert (Ec8 : QeqS (natQ 8 * Qinv (natQ 8)) 1)
    by (apply qeqS_intro; vm_compute; reflexivity).
  assert (Erg : natQ 8 * natQ (120*k*k + 151*k + 47)
                * (Qinv (natQ 8) * Qinv (natQ ((8*k+1) * (2*k+1) * (8*k+5) * (4*k+3))))
                == natQ (120*k*k + 151*k + 47)
                   * (natQ 8 * Qinv (natQ 8))
                   * Qinv (natQ ((8*k+1) * (2*k+1) * (8*k+5) * (4*k+3)))) by ring.
  rewrite Erg. rewrite (qeqS_imp _ _ Ec8). ring.
Defined.

Theorem coef_sharp : forall k : nat, (1 <= k)%nat ->
  QltS (acoef k * natQ (k * k)) (15 # 64).
Proof.
  intros k Hk.
  apply qltS_of_lt.
  rewrite (qeqS_imp _ _ (acoef_eq_c k Hk)).
  rewrite (qeqS_imp _ _ (tld_c_frac k Hk)).
  unfold Qdiv.
  assert (Erg2 : natQ (960*k*k + 1208*k + 376) * Qinv (natQ ((8*k+1)*(8*k+4)*(8*k+5)*(8*k+6)))
                 * natQ (k * k)
                 == (natQ (960*k*k + 1208*k + 376) * natQ (k * k))
                    * Qinv (natQ ((8*k+1)*(8*k+4)*(8*k+5)*(8*k+6)))) by ring.
  rewrite Erg2.
  rewrite <- (qeqS_imp _ _ (tld_natq_mul (960*k*k + 1208*k + 376) (k * k))).
  apply qltS_imp.
  apply (frac_ltP ((960*k*k + 1208*k + 376) * (k * k))
                  ((8*k+1)*(8*k+4)*(8*k+5)*(8*k+6)) 15 64).
  - apply tld_nat_pos_mul;
      [ apply tld_nat_pos_mul; [ apply tld_nat_pos_mul; lia | lia ] | lia ].
  - lia.
  - (* cross product: 64*k^2*(960k^2+1208k+376) < 15*Den8; the difference    *)
    (* 45568k^3+61376k^2+23280k+1800 has all-positive coefficients          *)
    apply (proj2 (Nat2Z.inj_lt _ _)).
    repeat (rewrite Nat2Z.inj_mul || rewrite Nat2Z.inj_add).
    assert (Zk0 : (0 <= Z.of_nat k)%Z) by (apply Nat2Z.is_nonneg).
    assert (A2p : (0 <= Z.of_nat k * Z.of_nat k)%Z).
    { rewrite <- Nat2Z.inj_mul. apply Nat2Z.is_nonneg. }
    assert (A3p : (0 <= Z.of_nat k * Z.of_nat k * Z.of_nat k)%Z).
    { rewrite <- Nat2Z.inj_mul. rewrite <- Nat2Z.inj_mul.
      apply Nat2Z.is_nonneg. }
    assert (HDiff : (15 * ((8 * Z.of_nat k + 1) * (8 * Z.of_nat k + 4)
                           * (8 * Z.of_nat k + 5) * (8 * Z.of_nat k + 6))
                     - (960 * (Z.of_nat k * Z.of_nat k) + 1208 * Z.of_nat k + 376)
                       * (Z.of_nat k * Z.of_nat k) * 64
                     = 45568 * (Z.of_nat k * Z.of_nat k * Z.of_nat k)
                       + 61376 * (Z.of_nat k * Z.of_nat k)
                       + 23280 * Z.of_nat k + 1800)%Z) by ring.
    lia.
Defined.

Print Assumptions coef_sharp.
Print Assumptions acoef_eq_c.
Print Assumptions frac_ltP.
Print Assumptions acoef_den_pos.

From Stdlib Require Import Extraction.
Separate Extraction acoef coef_sharp.
