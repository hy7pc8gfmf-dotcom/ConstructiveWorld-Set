(* Mission:      V-C1-3 periodic block bounds, part 2 of the secondary      *)
(*               split: the canonical linear bound theorem                  *)
(*               c1_periodic_block_linear_bound on the Z layer, derived by  *)
(*               contradiction from c1_periodic_block_exact_pow under the   *)
(*               cap M_num <= M_den*b^Cb, closing with strict Z.pow         *)
(*               exponent domination.                                       *)
(* Dependencies: Rocq Stdlib (Bool PArith NArith ZArith Lia) +              *)
(*               C0_SetOrderQ + C1_01_SetOrderCore + C1_02_BaseBExpansion   *)
(*               + C1_03_DiophantineRunBounds + C1_03a_QpowToolbox +        *)
(*               C1_03c_PeriodicBlockBounds_sub1.                           *)
(* References:   architecture spec v1.0 V-C1-3 (section 2.2); the deviation *)
(*               note below records the Z-layer re-cast and the quotient    *)
(*               +1 relaxation.                                             *)
(* Constructivity: zero axioms, zero Prop statements or fields, zero unsafe *)
(*               extraction; no Q, no Qpower, no eps slack; conclusion      *)
(*               carried by NleS (BoolEq over N.leb); all proofs            *)
(*               transparent (Defined).                                     *)
(* Build:        coqc C1_03c_PeriodicBlockBounds_sub2.v                     *)

From Stdlib Require Import Bool PArith NArith ZArith Lia.
Require Import C0_SetOrderQ C1_01_SetOrderCore C1_02_BaseBExpansion
  C1_03_DiophantineRunBounds C1_03a_QpowToolbox
  C1_03c_PeriodicBlockBounds_sub1.

Open Scope Z_scope.

(* Deviation note. Z-layer bypass per the desk adjudication of 20261205:    *)
(* the spec statement consumes the Qpower-face record field c1_pow_lb (the  *)
(* documented Qpower wall); the linear bound is re-cast on Z with explicit  *)
(* Z-power premises HP1 / HP2 and the verbatim spec quotient                *)
(* (E*s + (E+tau)*p + tau*Cb - 1) / tau, the conclusion face carried by     *)
(* NleS over N.leb. The periodic digit premise uses a window starting at    *)
(* NleS 0 j (as c1_periodic_E_scaled in C1_02), because the p-step block    *)
(* telescoping needs the equation at j = 0; the spec form starts at         *)
(* NleS 1 j and misses d_{s+p} = d_s, so the premise is strengthened and    *)
(* the conclusion unchanged. The exponent accounting keeps one unit of      *)
(* slack: with Q = E*s + (E+tau)*p + tau*Cb - 1 the contradiction closes    *)
(* on Q + 1 <= tau*W, the +1 relaxation of the floor division. Secondary    *)
(* split per desk adjudication 20261206: this leaf carries the linear       *)
(* bound; the exact identity and the witness live in the sibling leaf.      *)

(* === 1. power monotonicity helpers ======================================== *)

Lemma c1_zpow_lt_same_exp : forall (x y : Z) (k : N),
  (0 < x)%Z -> (x < y)%Z -> (0 < Z.of_N k)%Z ->
  (Z.pow x (Z.of_N k) < Z.pow y (Z.of_N k))%Z.
Proof.
  intros x y k Hx Hxy Hk.
  induction k as [|k IH] using N.peano_rect.
  - change (Z.of_N N0) with 0%Z in Hk. lia.
  - replace (Z.of_N (N.succ k))%Z with (Z.succ (Z.of_N k))%Z by lia.
    rewrite !Z.pow_succ_r by (destruct k as [|q]; cbn; lia).
    destruct (Z.eq_dec (Z.of_N k) 0) as [Hz | Hnz].
    + rewrite Hz, !Z.pow_0_r. lia.
    + assert (Hkk : (0 < Z.of_N k)%Z) by lia.
      pose proof (IH Hkk) as IHx.
      assert (Hxk : (0 < Z.pow x (Z.of_N k))%Z)
        by (apply Z.pow_pos_nonneg; [exact Hx | lia]).
      assert (Hyk : (0 < Z.pow y (Z.of_N k))%Z)
        by (apply Z.pow_pos_nonneg; [lia | lia]).
      assert (Hy0 : (0 < y)%Z) by lia.
      assert (H1 : (x * Z.pow x (Z.of_N k) < y * Z.pow x (Z.of_N k))%Z)
        by (apply (proj1 (Z.mul_lt_mono_pos_r _ _ _ Hxk)); exact Hxy).
      assert (H2 : (y * Z.pow x (Z.of_N k) < y * Z.pow y (Z.of_N k))%Z)
        by (apply (proj1 (Z.mul_lt_mono_pos_l _ _ _ Hy0)); exact IHx).
      lia.
Defined.

Lemma c1_pow_cap_mono : forall (b M_num M_den : Z) (tau Cb : N),
  (0 < b)%Z -> (0 < M_num)%Z -> ZleS M_num (M_den * Z.pow b (Z.of_N Cb)) ->
  ZleS (Z.pow M_num (Z.of_N tau))
       (Z.pow M_den (Z.of_N tau) * Z.pow b (Z.of_N (tau * Cb))).
Proof.
  intros b M_num M_den tau Cb Hb HMn Hcap.
  hyp_ZleS Hcap Hcapz.
  assert (HCb0 : (0 <= Z.of_N Cb)%Z) by (destruct Cb as [|q]; cbn; lia).
  assert (Hbc : (0 < Z.pow b (Z.of_N Cb))%Z)
    by (apply Z.pow_pos_nonneg; [lia | exact HCb0]).
  assert (HMd : (0 < M_den)%Z) by nia.
  assert (Hstep : (Z.pow M_num (Z.of_N tau)
                 <= Z.pow M_den (Z.of_N tau)
                    * Z.pow b (Z.of_N (tau * Cb)))%Z).
  { eapply Z.le_trans.
    - apply Z.pow_le_mono.
      + split; [exact HMn | exact Hcapz].
      + reflexivity.
    - rewrite c1_zpow_mul_pos by assumption.
      replace (Z.pow b (Z.of_N (tau * Cb)))%Z
        with (Z.pow b (Z.of_N Cb * Z.of_N tau))%Z
        by (rewrite N2Z.inj_mul, Z.mul_comm; reflexivity).
      rewrite <- Z.pow_mul_r;
        [reflexivity | exact HCb0 | destruct tau as [|q]; cbn; lia]. }
  apply c1_zle_face. exact Hstep.
Defined.

Lemma c1_zpow3_le : forall (b x y z t : Z),
  (0 < b)%Z -> (0 <= x)%Z -> (0 <= y)%Z -> (0 <= z)%Z ->
  (x + y + z <= t)%Z ->
  (Z.pow b x * Z.pow b y * Z.pow b z <= Z.pow b t)%Z.
Proof.
  intros b x y z t Hb Hx Hy Hz Hle.
  assert (Hxy : (0 <= x + y)%Z) by lia.
  rewrite <- (Z.pow_add_r b x y Hx Hy).
  rewrite <- (Z.pow_add_r b (x + y) z Hxy Hz).
  apply zpow_le_mono; [exact Hb | exact Hle].
Defined.

(* === 2. the canonical linear bound ======================================== *)

Theorem c1_periodic_block_linear_bound :
  forall (b d0 : Z) (dg : N -> Z) (M_num M_den : Z) (E tau Cb s p W : N),
    (1 < b)%Z -> (0 < M_num)%Z -> (0 < M_den)%Z ->
    NleS 1%N tau -> NleS 1%N p -> NleS p W ->
    (forall j : N, NleS 0%N j -> NleS j (W - p)%N ->
       ZeqS (dg (s + j + p)%N) (dg (s + j)%N)) ->
    ZleS M_num (M_den * Z.pow b (Z.of_N Cb)) ->
    ZleS (Z.pow M_den (Z.of_N tau))
         (Z.pow M_num (Z.of_N tau)
          * Z.pow (Z.pow b (Z.of_N p) - 1) (Z.of_N E)) ->
    ZleS (Z.pow b (Z.of_N (tau * W)))
         (Z.pow b (Z.of_N (E * s))
          * Z.pow (Z.pow b (Z.of_N p) - 1) (Z.of_N tau)) ->
    NleS W (N.div (E * s + (E + tau) * p + tau * Cb - 1)%N tau).
Proof.
  intros b d0 dg M_num M_den E tau Cb s p W Hb HMn HMd Htau Hp1 HpW Hper Hcap HP1 HP2.
  unfold NleS.
  destruct (N.leb W (N.div (E * s + (E + tau) * p + tau * Cb - 1)%N tau)) eqn:Ec.
  - exact (booleq_refl true).
  - exfalso.
    hyp_NleS Htau Htauz. hyp_NleS Hp1 Hp1N.
    assert (Hb2 : (0 < b)%Z) by lia.
    pose proof (c1_periodic_block_exact_pow b d0 dg M_num M_den E tau s p W
                Hb2 HMn HMd Htau Hp1 HpW Hper HP1 HP2) as HX.
    hyp_ZleS HX HXz.
    pose proof (c1_pow_cap_mono b M_num M_den tau Cb Hb2 HMn Hcap) as HMC.
    hyp_ZleS HMC HMCz.
    assert (Ht0 : (0 <= Z.of_N tau)%Z) by (destruct tau as [|q]; cbn; lia).
    assert (Htn : (0 <> tau)%N) by lia.
    pose proof (N.div_mod (E * s + (E + tau) * p + tau * Cb - 1)%N tau
                (not_eq_sym Htn)) as Hdm.
    pose proof (N.mod_upper_bound (E * s + (E + tau) * p + tau * Cb - 1)%N tau
                (not_eq_sym Htn)) as Hmod.
    apply N.leb_gt in Ec.
    assert (HT1 : (tau * N.div (E * s + (E + tau) * p + tau * Cb - 1)%N tau + tau
                   <= tau * W)%N) by nia.
    assert (Hge : (E * s + p * (E + tau) + tau * Cb <= tau * W)%N) by lia.
    assert (Hq0 : forall n : N, (0 <= Z.of_N n)%Z)
      by (intros n0; destruct n0 as [|q]; cbn; lia).
    assert (Hbp1 : (0 < Z.pow b (Z.of_N p) - 1)%Z).
    { assert (Hpge : (Z.pow b 1 <= Z.pow b (Z.of_N p))%Z)
        by (apply zpow_le_mono; [lia | lia]).
      rewrite Z.pow_1_r in Hpge. lia. }
    assert (HEt0 : (0 < Z.of_N (E + tau))%Z) by lia.
    assert (Hst : (Z.pow (Z.pow b (Z.of_N p) - 1) (Z.of_N (E + tau))
                 < Z.pow b (Z.of_N p * Z.of_N (E + tau)))%Z).
    { replace (Z.pow b (Z.of_N p * Z.of_N (E + tau)))%Z
        with (Z.pow (Z.pow b (Z.of_N p)) (Z.of_N (E + tau)))%Z.
      2:{ assert (HpN0 : (0 <= Z.of_N p)%Z) by (destruct p as [|q]; cbn; lia).
          assert (HtN0 : (0 <= Z.of_N (E + tau))%Z)
            by (destruct (E + tau)%N as [|q]; cbn; lia).
          rewrite <- Z.pow_mul_r;
            [reflexivity | exact HpN0 | exact HtN0]. }
      assert (Hxy2 : (Z.pow b (Z.of_N p) - 1 < Z.pow b (Z.of_N p))%Z) by lia.
      apply (c1_zpow_lt_same_exp (Z.pow b (Z.of_N p) - 1) (Z.pow b (Z.of_N p))
               (E + tau) Hbp1 Hxy2 HEt0). }
    assert (Hpe : (Z.of_N p * Z.of_N (E + tau))%Z = Z.of_N (p * (E + tau))%N)
      by (symmetry; apply N2Z.inj_mul).
    assert (Hchain : (Z.pow b (Z.of_N (tau * Cb)) * Z.pow b (Z.of_N (E * s))
                      * Z.pow b (Z.of_N p * Z.of_N (E + tau))
                      <= Z.pow b (Z.of_N (tau * W)))%Z).
    { rewrite Hpe.
      apply (c1_zpow3_le b (Z.of_N (tau * Cb)) (Z.of_N (E * s))
              (Z.of_N (p * (E + tau))) (Z.of_N (tau * W)) Hb2
              (Hq0 (tau * Cb)%N) (Hq0 (E * s)%N) (Hq0 (p * (E + tau))%N)).
      rewrite <- !N2Z.inj_add. apply N2Z.inj_le. lia. }
    assert (HBC0 : (0 < Z.pow b (Z.of_N (tau * Cb))
                    * Z.pow b (Z.of_N (E * s)))%Z).
    { pose proof (Z.pow_pos_nonneg b (Z.of_N (tau * Cb)) Hb2 (Hq0 (tau * Cb)%N)).
      pose proof (Z.pow_pos_nonneg b (Z.of_N (E * s)) Hb2 (Hq0 (E * s)%N)).
      nia. }
    assert (Hstep1 : (Z.pow (Z.pow b (Z.of_N p) - 1) (Z.of_N (E + tau))
                      * (Z.pow b (Z.of_N (tau * Cb)) * Z.pow b (Z.of_N (E * s)))
                    < Z.pow b (Z.of_N p * Z.of_N (E + tau))
                      * (Z.pow b (Z.of_N (tau * Cb)) * Z.pow b (Z.of_N (E * s))))%Z)
      by (apply (proj1 (Z.mul_lt_mono_pos_r _ _ _ HBC0)); exact Hst).
    assert (HAd0 : (0 < Z.pow M_den (Z.of_N tau))%Z)
      by (pose proof (Z.pow_pos_nonneg M_den (Z.of_N tau) HMd Ht0); lia).
    assert (Hstep2 : (Z.pow M_den (Z.of_N tau)
                      * (Z.pow b (Z.of_N (tau * Cb)) * Z.pow b (Z.of_N (E * s))
                         * Z.pow b (Z.of_N p * Z.of_N (E + tau)))
                    <= Z.pow M_den (Z.of_N tau) * Z.pow b (Z.of_N (tau * W)))%Z)
      by (apply (proj1 (Z.mul_le_mono_pos_l _ _ _ HAd0)); exact Hchain).
    assert (Hstep3 : (Z.pow M_den (Z.of_N tau)
                      * (Z.pow (Z.pow b (Z.of_N p) - 1) (Z.of_N (E + tau))
                         * (Z.pow b (Z.of_N (tau * Cb)) * Z.pow b (Z.of_N (E * s))))
                    < Z.pow M_den (Z.of_N tau)
                      * (Z.pow b (Z.of_N p * Z.of_N (E + tau))
                         * (Z.pow b (Z.of_N (tau * Cb)) * Z.pow b (Z.of_N (E * s)))))%Z)
      by (apply (proj1 (Z.mul_lt_mono_pos_l _ _ _ HAd0)); exact Hstep1).
    assert (HCF0 : (0 < Z.pow b (Z.of_N (E * s))
                    * Z.pow (Z.pow b (Z.of_N p) - 1) (Z.of_N (E + tau)))%Z).
    { pose proof (Z.pow_pos_nonneg b (Z.of_N (E * s)) Hb2 (Hq0 (E * s)%N)).
      pose proof (Z.pow_pos_nonneg (Z.pow b (Z.of_N p) - 1)
                    (Z.of_N (E + tau)) Hbp1 (Hq0 (E + tau)%N)).
      nia. }
    assert (HAMP : (Z.pow M_num (Z.of_N tau) * (Z.pow b (Z.of_N (E * s))
                     * Z.pow (Z.pow b (Z.of_N p) - 1) (Z.of_N (E + tau)))
                  <= Z.pow M_den (Z.of_N tau) * Z.pow b (Z.of_N (tau * Cb))
                     * (Z.pow b (Z.of_N (E * s))
                        * Z.pow (Z.pow b (Z.of_N p) - 1) (Z.of_N (E + tau))))%Z).
    { apply (proj1 (Z.mul_le_mono_pos_r (Z.pow M_num (Z.of_N tau))
              (Z.pow M_den (Z.of_N tau) * Z.pow b (Z.of_N (tau * Cb)))
              (Z.pow b (Z.of_N (E * s))
               * Z.pow (Z.pow b (Z.of_N p) - 1) (Z.of_N (E + tau))) HCF0)).
      exact HMCz. }
    lia.
Defined.

Print Assumptions c1_periodic_block_linear_bound.
