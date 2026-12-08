(** * planb5_hesc18_assembly: Hesc18 limb-2 escape chain assembly.

    Mission.  The Hesc18 limb-2 escape chain at the calibration pair (planb3_g1_A,
      planb3_g1_B): planb5_esc18_reduce reduces window faces at n and S n to the three-limb escape body at
      the same-index pick (sigT-carried); planb5_esc18_forced is the forced band route over 1 <= q <=
      558240; planb5_esc18_window_route is the window face above the band with dodge determinant Delta
      (planb_b_nlo q) <> 0 as an explicit positional premise; planb5_esc18_global is the dispatch.

    Dependencies.  piu_mu_criterion; planb1_hcage_zerotouch_prescription (planb_b_nlo, planb_b_esc_E1_lo_nat,
      planb_b_esc_E3_nat, planb_b_anchor_E3_mid, piu_mu_NleT-carried); planb3_g1_calib; LW0LeibWindow
      (leiblw_Id carrier); Stdlib QArith, ZArith, Arith, Bool, Qpower, List;
      Lia at Z-domain bookkeeping steps only.

    References.  The two-indicator dodge prescription with the Z.eqb selection reading and
      the sigT carrier; the sigma = 18 escape faces at the lower-edge witness planb_b_nlo; the
      Nat2Z lift pattern and the stdlib Gauss theorem Z.gauss.

    Constructivity.  Statement faces are Set-carried only: escape faces ride sigT over piu_mu_and3
      of piu_mu_QleT and piu_mu_ZleT, band certificates ride piu_mu_and2, numeric ground faces are
      leiblw_Id boolean identities.  No Prop-sorted statement is declared: the dodge pair, the
      contrapositive upgrade, the inject bridges and the band extractors live as proof-internal
      assertions.  vm_compute confined to concrete numeric pins; theorems close transparent,
      every face closes under the global context.

    Build.  coqc -native-compiler no -q -Q . "" planb5_hesc18_assembly.v (Rocq 9.3.0, serial single lane under cpu_guard_v3). *)

From Stdlib Require Import QArith.QArith.
From Stdlib Require Import ZArith Arith.Arith Bool.Bool Lia.
From Stdlib Require Import Qpower.
From Stdlib Require Import List.
Import ListNotations.
Require Import piu_mu_criterion.
Require Import planb1_hcage_zerotouch_prescription.
Require Import planb3_g1_calib.
Require Import LW0LeibWindow.

(* ================================================================== *)
(* Section 1. The kappa-square ground pin and the two window          *)
(*            adapters into the Hesc18 limb slots.                    *)
(* ================================================================== *)

(* The kappa-square ground pin: (35831808 # 1)^2 is 2^28 * 3^14        *)
(* (35831808 = 2^14 * 3^7), as a Set-carried identity certificate.     *)
Example planb5_adapt_kappa2_pin : leiblw_Id (35831808 ^ 2)%Z (2 ^ 28 * 3 ^ 14)%Z.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* Adapter 1: the E1_lo window face into the Hesc18 limb-1 slot at     *)
(* n = planb_b_nlo q - the non-strict Q face inject_Z (2*q) <=         *)
(* epos (2*n).  The source limb is the piu_mu_NleT-carried growth face *)
(* of planb1; the Nat2Z monotone lift carries it to Z and              *)
(* piu_mu_Zle_Qle carries it to Q.                                     *)
Lemma planb5_adapt_E1_limb1 : forall q : nat, (1 <= q)%nat ->
  piu_mu_QleT (inject_Z (Z.of_nat (2 * q)))
              (piu_mu_epos (2 * planb_b_nlo q)).
Proof.
  intros q Hq.
  destruct (planb_b_esc_E1_lo_nat q (piu_mu_NleT_i 1 q Hq)) as [H1].
  pose proof (proj1 (Nat2Z.inj_le _ _) H1) as Hz0.
  rewrite Nat2Z.inj_pow in Hz0.
  change (Z.of_nat 2) with 2%Z in Hz0.
  exact (piu_mu_Zle_Qle (Z.of_nat (2 * q))
           (2 ^ Z.of_nat (2 * planb_b_nlo q)) Hz0).
Defined.

(* The Q-setoid inject bridges used by the limb-3 adapters.  They live *)
(* as proof-internal assertions: the source face declared them as      *)
(* Prop-sorted helper statements consumed at proof positions only.     *)
(*   Hmul: inject_Z is multiplicative up to the Q setoid equality;     *)
(*   Hsq:  the square of an inject form at the fixed exponent 2;       *)
(*   Hpow: inject_Z commutes with nat-indexed powers on positive       *)
(*         bases.                                                      *)

(* Adapter 2: the E3_nat growth face into the Hesc18 limb-3 slot at    *)
(* n = planb_b_nlo q - the squared Q face epos (18*n)^2 <=             *)
(* (35831808 # 1)^2 * q^20, where (35831808 # 1)^2 = 2^28 * 3^14 by    *)
(* the kappa-square pin.  Both faces are rewritten into inject_Z form  *)
(* by the inject bridges, and the resulting Z ordering is the Nat2Z    *)
(* lift of the piu_mu_NleT-carried nat face.                           *)
Lemma planb5_adapt_E3_limb3 : forall q : nat, (1 <= q)%nat ->
  piu_mu_QleT (Qpower (piu_mu_epos (18 * planb_b_nlo q)) (Z.of_nat 2))
    (Qpower (35831808 # 1)%Q (Z.of_nat 2)
     * Qpower (inject_Z (Z.of_nat q)) (Z.of_nat (18 + 2)))%Q.
Proof.
  intros q Hq.
  assert (Hmul : forall x y : Z, inject_Z (x * y) == inject_Z x * inject_Z y)
    by (intros x y; unfold inject_Z, Qmult, Qeq; cbn; ring).
  assert (Hsq : forall z : Z, Qpower (inject_Z z) (Z.of_nat 2) == inject_Z (z * z))
    by (intros z; unfold inject_Z, Qpower, Qeq; cbn; ring).
  assert (Hpow : forall (z : Z) (k : nat), (0 < z)%Z ->
                 inject_Z (z ^ Z.of_nat k) == Qpower (inject_Z z) (Z.of_nat k)).
  { intros z k Hz. induction k as [|k IH].
    - cbn [Z.of_nat]. rewrite Z.pow_0_r, Qpower_0_r. reflexivity.
    - assert (Hne : ~ (inject_Z z == 0)%Q).
      { intro Hc. unfold inject_Z, Qeq in Hc. cbn [Qnum Qden] in Hc. lia. }
      assert (Hs : (Z.of_nat (Datatypes.S k) = Z.of_nat k + 1)%Z) by lia.
      rewrite Hs.
      rewrite Qpower_plus by exact Hne.
      replace (Qpower (inject_Z z) 1) with (inject_Z z) by reflexivity.
      rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r.
      rewrite Hmul. rewrite IH. reflexivity. }
  destruct (planb_b_esc_E3_nat q (piu_mu_NleT_i 1 q Hq)) as [Hn].
  pose proof (proj1 (Nat2Z.inj_le _ _) Hn) as HZ.
  repeat rewrite Nat2Z.inj_mul in HZ.
  repeat rewrite Nat2Z.inj_pow in HZ.
  (* keep the numerals folded so the pin rewrite matches *)
  change (Z.of_nat 2) with 2%Z in HZ.
  change (Z.of_nat 28) with 28%Z in HZ.
  change (Z.of_nat 3) with 3%Z in HZ.
  change (Z.of_nat 14) with 14%Z in HZ.
  (* 36 * nlo = 18 * nlo + 18 * nlo, then the square reads off *)
  assert (Hz36 : (Z.of_nat (36 * planb_b_nlo q)
                  = Z.of_nat (18 * planb_b_nlo q)
                    + Z.of_nat (18 * planb_b_nlo q))%Z).
  { replace (36 * planb_b_nlo q)%nat
      with ((18 * planb_b_nlo q) + (18 * planb_b_nlo q))%nat by lia.
    apply Nat2Z.inj_add. }
  rewrite Hz36 in HZ.
  rewrite Z.pow_add_r in HZ by lia.
  assert (Hkappa : (35831808 ^ 2 = 2 ^ 28 * 3 ^ 14)%Z)
    by (vm_compute; reflexivity).
  rewrite <- Hkappa in HZ.
  apply piu_mu_QleT_i.
  unfold piu_mu_epos.
  change (Z.of_nat (18 + 2)) with (Z.of_nat 20).
  rewrite (Hsq (2 ^ Z.of_nat (18 * planb_b_nlo q))%Z).
  change (Qpower (35831808 # 1)%Q (Z.of_nat 2))
    with (inject_Z (35831808 ^ 2)%Z).
  rewrite <- (Hpow (Z.of_nat q) 20%nat ltac:(lia)).
  rewrite <- (Hmul (35831808 ^ 2)%Z ((Z.of_nat q) ^ Z.of_nat 20)%Z).
  destruct (piu_mu_Zle_Qle _ _ HZ) as [HQ].
  exact HQ.
Defined.

(* ================================================================== *)
(* Section 2. Modulus-bound glue certificates for the large decimal    *)
(*            bounds (successor equations over the band tables).      *)
(* ================================================================== *)

Example planb5_esc18_e558241 : leiblw_Id (558241 =? S 558240)%nat true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

Example planb5_esc18_e46038 : leiblw_Id (46038 =? S 46037)%nat true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

Example planb5_esc18_e160313 : leiblw_Id (160313 =? S 160312)%nat true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

Example planb5_esc18_e13221 : leiblw_Id (13221 =? S 13220)%nat true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* ================================================================== *)
(* Section 3. The window supply faces at the shifted witness           *)
(*            S (planb_b_nlo q): the limb-1 Q face and the limb-3      *)
(*            squared Q face above the forced band (threshold          *)
(*            558241), with the threshold literal certificates.        *)
(* ================================================================== *)

(* The limb-1 Q face at the shifted witness: the lower-edge limb       *)
(* lifted one exponent step by pow monotonicity (2 * nlo q <=          *)
(* 2 * S (nlo q)), then carried to the non-strict Q face by the        *)
(* Nat2Z monotone lift and the Z-to-Q bridge.                          *)
Lemma planb5_esc18_E1p_Q : forall q : nat, (1 <= q)%nat ->
  piu_mu_QleT (inject_Z (Z.of_nat (2 * q)))
              (piu_mu_epos (2 * S (planb_b_nlo q))).
Proof.
  intros q Hq.
  assert (He : (2 * q <= 2 ^ (2 * S (planb_b_nlo q)))%nat).
  { destruct (planb_b_esc_E1_lo_nat q (piu_mu_NleT_i 1 q Hq)) as [He1].
    apply (Nat.le_trans _ (2 ^ (2 * planb_b_nlo q))).
    - exact He1.
    - apply Nat.pow_le_mono_r; lia. }
  pose proof (proj1 (Nat2Z.inj_le _ _) He) as Hz.
  rewrite Nat2Z.inj_pow in Hz.
  change (Z.of_nat 2) with 2%Z in Hz.
  exact (piu_mu_Zle_Qle (Z.of_nat (2 * q))
           (2 ^ Z.of_nat (2 * S (planb_b_nlo q))) Hz).
Defined.

(* Reach-side threshold literal: the tight difference at q = 558241    *)
(* is a positive 118-digit numeral, carried as a Set identity.         *)
Example planb5_esc_E3p_diff_z :
  leiblw_Id (3 ^ 14 * 558241 ^ 20 - 2 ^ 404)%Z
    1324215486919340883998652641212999504656683129697344240072442297383674950759829516550371797744109912635043423515356153%Z.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* Non-reach side: at q = 558240 the growth face fails at witness      *)
(* S (nlo q) = 12, so the threshold 558241 is tight.                   *)
Example planb5_esc_E3p_noreach_z :
  leiblw_Id (Z.leb (2 ^ 404) (3 ^ 14 * 558240 ^ 20)) false.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* The limb-3 squared Q face at the shifted witness S (nlo q): the     *)
(* nat growth face at threshold 558241 is proven here as a proof-      *)
(* internal assertion (parity split on log2 q with the q^2             *)
(* absorption at the 2^20 / 2^21 floor, and the below-2^20 route       *)
(* through the 2^432 bound), then carried to the squared Q face by     *)
(* the inject bridges and the kappa-square pin.                        *)
Lemma planb5_esc18_E3p_Q : forall q : nat, (558241 <= q)%nat ->
  piu_mu_QleT (Qpower (piu_mu_epos (18 * S (planb_b_nlo q))) (Z.of_nat 2))
    (Qpower (35831808 # 1)%Q (Z.of_nat 2)
     * Qpower (inject_Z (Z.of_nat q)) (Z.of_nat (18 + 2)))%Q.
Proof.
  intros q Hq.
  assert (Hmul : forall x y : Z, inject_Z (x * y) == inject_Z x * inject_Z y)
    by (intros x y; unfold inject_Z, Qmult, Qeq; cbn; ring).
  assert (Hsq : forall z : Z, Qpower (inject_Z z) (Z.of_nat 2) == inject_Z (z * z))
    by (intros z; unfold inject_Z, Qpower, Qeq; cbn; ring).
  assert (Hpow : forall (z : Z) (k : nat), (0 < z)%Z ->
                 inject_Z (z ^ Z.of_nat k) == Qpower (inject_Z z) (Z.of_nat k)).
  { intros z k Hz. induction k as [|k IH].
    - cbn [Z.of_nat]. rewrite Z.pow_0_r, Qpower_0_r. reflexivity.
    - assert (Hne : ~ (inject_Z z == 0)%Q).
      { intro Hc. unfold inject_Z, Qeq in Hc. cbn [Qnum Qden] in Hc. lia. }
      assert (Hs : (Z.of_nat (Datatypes.S k) = Z.of_nat k + 1)%Z) by lia.
      rewrite Hs.
      rewrite Qpower_plus by exact Hne.
      replace (Qpower (inject_Z z) 1) with (inject_Z z) by reflexivity.
      rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r.
      rewrite Hmul. rewrite IH. reflexivity. }
  assert (Hq1 : (1 <= q)%nat).
  { apply (Nat.le_trans 1%nat 558241%nat q%nat).
    - assert (He : (558241 = S 558240)%nat) by (vm_compute; reflexivity).
      rewrite He. apply (le_n_S 0%nat 558240%nat). apply Nat.le_0_l.
    - exact Hq. }
  assert (Hr2 : (2 ^ 404 <= 3 ^ 14 * q ^ 20)%nat).
  { apply (Nat.le_trans _ (3 ^ 14 * 558241 ^ 20)).
    - (* the threshold reach, transported from the binary-Z literal *)
      assert (Hd : (3 ^ 14 * 558241 ^ 20 - 2 ^ 404)%Z
                   = 1324215486919340883998652641212999504656683129697344240072442297383674950759829516550371797744109912635043423515356153%Z)
        by (vm_compute; reflexivity).
      assert (Hz : (2 ^ 404 <= 3 ^ 14 * 558241 ^ 20)%Z) by lia.
      apply (proj2 (Nat2Z.inj_le (2 ^ 404) (3 ^ 14 * 558241 ^ 20))).
      rewrite Nat2Z.inj_mul, Nat2Z.inj_pow, Nat2Z.inj_pow, Nat2Z.inj_pow.
      replace (Z.of_nat 2) with 2%Z by reflexivity.
      replace (Z.of_nat 404) with 404%Z by reflexivity.
      replace (Z.of_nat 3) with 3%Z by reflexivity.
      replace (Z.of_nat 14) with 14%Z by reflexivity.
      replace (Z.of_nat 558241) with 558241%Z by reflexivity.
      replace (Z.of_nat 20) with 20%Z by reflexivity.
      exact Hz.
    - apply Nat.mul_le_mono_l. apply Nat.pow_le_mono_l; lia. }
  assert (Hnl : (planb_b_nlo q <= S (Nat.div2 (Nat.log2 q + 2)))%nat).
  { unfold planb_b_nlo. cbv zeta.
    destruct (Nat.ltb (2 ^ (2 * Nat.div2 (Nat.log2 q + 2))) (2 * q));
      cbn; lia. }
  assert (Hnat : (2 ^ (36 * S (planb_b_nlo q))
                  <= 2 ^ 28 * 3 ^ 14 * q ^ 20)%nat).
  { destruct (le_lt_dec (2 ^ 20) q) as [Hbig | Hsmall].
    - (* case from 2^20: the E3 chain with the q^2 absorption *)
      destruct (Nat.log2_spec q) as [Hge Hlt]; [exact Hq1 |].
      assert (Hnlt : ~ (Nat.log2 q < 20)%nat).
      { intro Hc.
        destruct (Nat.log2_lt_pow2 q 20 Hq1) as [_ Hf].
        apply Hf in Hc. lia. }
      assert (Hl20 : (20 <= Nat.log2 q)%nat) by lia.
      destruct (Nat.Even_or_Odd (Nat.log2 q)) as [[k Hk] | [k Hk]].
      + (* even log2 q = 2*k: nlo q = k + 1, exponent excess 72 *)
        assert (Hnlok : planb_b_nlo q = S (Nat.div2 (Nat.log2 q))%nat).
        { assert (Hd2 : (Nat.div2 (Nat.log2 q + 2)
                         = S (Nat.div2 (Nat.log2 q)))%nat).
          { replace (Nat.log2 q + 2)%nat with (S (S (Nat.log2 q)))%nat by lia.
            reflexivity. }
          unfold planb_b_nlo. cbv zeta. rewrite Hd2.
          destruct (Nat.ltb (2 ^ (2 * S (Nat.div2 (Nat.log2 q)))) (2 * q))
            eqn:Hc.
          - exfalso. apply Nat.ltb_lt in Hc.
            rewrite Hk in Hc, Hlt. rewrite Nat.div2_double in Hc.
            assert (H2q : (2 * q < 2 ^ (2 * S k))%nat).
            { replace (2 * S k)%nat with (S (S (2 * k)))%nat by lia.
              rewrite Nat.pow_succ_r'.
              apply (proj1 (Nat.mul_lt_mono_pos_l 2 q (2 ^ S (2 * k))
                              (Nat.lt_0_succ 1))).
              exact Hlt. }
            lia.
          - reflexivity. }
        rewrite Hk in Hnlok. rewrite Nat.div2_double in Hnlok.
        assert (Hexp : (36 * S (planb_b_nlo q)
                        <= 18 * Nat.log2 q + 72)%nat) by lia.
        apply (Nat.le_trans _ (2 ^ (18 * Nat.log2 q + 72))).
        * apply Nat.pow_le_mono_r; lia.
        * rewrite Nat.pow_add_r.
          replace (18 * Nat.log2 q)%nat with (Nat.log2 q * 18)%nat by lia.
          rewrite Nat.pow_mul_r.
          assert (Hq18 : ((2 ^ Nat.log2 q) ^ 18 <= q ^ 18)%nat).
          { apply Nat.pow_le_mono_l. exact Hge. }
          apply (Nat.le_trans _ (q ^ 18 * 2 ^ 72)).
          { apply Nat.mul_le_mono; [exact Hq18 | apply Nat.le_refl]. }
          assert (Hq20 : (2 ^ 20 <= q)%nat).
          { apply (Nat.le_trans _ (2 ^ Nat.log2 q)).
            { apply Nat.pow_le_mono_r; lia. }
            exact Hge. }
          assert (Hqq : (2 ^ 20 * 2 ^ 20 <= q * q)%nat)
            by (apply Nat.mul_le_mono; exact Hq20).
          assert (Hkey : (2 ^ 72 <= 2 ^ 28 * 3 ^ 14 * (q * q))%nat).
          { replace 72%nat with (28 + 44)%nat by (vm_compute; reflexivity).
            rewrite Nat.pow_add_r.
            replace 44%nat with (4 + 40)%nat by (vm_compute; reflexivity).
            rewrite Nat.pow_add_r.
            assert (H4 : (2 ^ 4 <= 2 ^ 21)%nat)
              by (apply Nat.pow_le_mono_r; lia).
            assert (Hstep0 : (2 ^ 4 * 2 ^ 40 <= 2 ^ 21 * 2 ^ 40)%nat)
              by (apply Nat.mul_le_mono; [exact H4 | apply Nat.le_refl]).
            assert (Hstep1 : (2 ^ 21 * 2 ^ 40 <= 3 ^ 14 * (2 ^ 20 * 2 ^ 20))%nat).
            { apply Nat.mul_le_mono.
              - destruct planb_b_anchor_E3_mid as [Ham]. exact Ham.
              - replace 40%nat with (20 + 20)%nat by (vm_compute; reflexivity).
                rewrite Nat.pow_add_r. apply Nat.le_refl. }
            assert (Hstep2 : (3 ^ 14 * (2 ^ 20 * 2 ^ 20) <= 3 ^ 14 * (q * q))%nat)
              by (apply Nat.mul_le_mono_l; exact Hqq).
            apply (Nat.le_trans _ (2 ^ 28 * (2 ^ 21 * 2 ^ 40))).
            { apply Nat.mul_le_mono_l. exact Hstep0. }
            apply (Nat.le_trans _ (2 ^ 28 * (3 ^ 14 * (2 ^ 20 * 2 ^ 20)))).
            { apply Nat.mul_le_mono_l. exact Hstep1. }
            apply (Nat.le_trans _ (2 ^ 28 * (3 ^ 14 * (q * q)))).
            { apply Nat.mul_le_mono_l. exact Hstep2. }
            rewrite Nat.mul_assoc. apply Nat.le_refl. }
          replace (q ^ 20)%nat with (q ^ 2 * q ^ 18)%nat
            by (rewrite <- (Nat.pow_add_r q 2 18); f_equal;
                vm_compute; reflexivity).
          assert (Hrq : (q ^ 18 * (2 ^ 28 * 3 ^ 14 * (q * q))
                         = 2 ^ 28 * 3 ^ 14 * (q ^ 2 * q ^ 18))%nat).
          { replace (q ^ 2)%nat with (q * q)%nat
              by (change (q ^ 2)%nat with (q ^ (1 + 1))%nat;
                  rewrite Nat.pow_add_r; rewrite !Nat.pow_1_r; reflexivity).
            rewrite Nat.mul_assoc.
            rewrite (Nat.mul_comm (q ^ 18) (2 ^ 28 * 3 ^ 14)).
            rewrite <- Nat.mul_assoc.
            rewrite (Nat.mul_comm (q ^ 18) (q * q)).
            reflexivity. }
          apply (Nat.le_trans _ (q ^ 18 * (2 ^ 28 * 3 ^ 14 * (q * q)))).
          { apply Nat.mul_le_mono; [apply Nat.le_refl | exact Hkey]. }
          rewrite Hrq. apply Nat.le_refl.
      + (* odd log2 q = 2*k+1: witness at most k + 2, excess 90 *)
        assert (Hd : (Nat.log2 q + 2
                      = 2 * Nat.div2 (Nat.log2 q + 2)
                      + Nat.b2n (Nat.odd (Nat.log2 q + 2)))%nat)
          by apply Nat.div2_odd.
        assert (Hb : (Nat.b2n (Nat.odd (Nat.log2 q + 2)) <= 1)%nat).
        { destruct (Nat.odd (Nat.log2 q + 2)); cbn; lia. }
        assert (Hexp : (36 * S (planb_b_nlo q)
                        <= 18 * Nat.log2 q + 90)%nat) by lia.
        apply (Nat.le_trans _ (2 ^ (18 * Nat.log2 q + 90))).
        { apply Nat.pow_le_mono_r; lia. }
        rewrite Nat.pow_add_r.
        replace (18 * Nat.log2 q)%nat with (Nat.log2 q * 18)%nat by lia.
        rewrite Nat.pow_mul_r.
        assert (Hq18 : ((2 ^ Nat.log2 q) ^ 18 <= q ^ 18)%nat).
        { apply Nat.pow_le_mono_l. exact Hge. }
        apply (Nat.le_trans _ (q ^ 18 * 2 ^ 90)).
        { apply Nat.mul_le_mono; [exact Hq18 | apply Nat.le_refl]. }
        assert (Hq21 : (2 ^ 21 <= q)%nat).
        { apply (Nat.le_trans _ (2 ^ Nat.log2 q)).
          { apply Nat.pow_le_mono_r; lia. }
          exact Hge. }
        assert (Hqq : (2 ^ 21 * 2 ^ 21 <= q * q)%nat)
          by (apply Nat.mul_le_mono; exact Hq21).
        assert (Hkey : (2 ^ 90 <= 2 ^ 28 * 3 ^ 14 * (q * q))%nat).
        { replace 90%nat with (28 + 62)%nat by (vm_compute; reflexivity).
          rewrite Nat.pow_add_r.
          replace 62%nat with (20 + 42)%nat by (vm_compute; reflexivity).
          rewrite Nat.pow_add_r.
          assert (H20 : (2 ^ 20 <= 2 ^ 21)%nat)
            by (apply Nat.pow_le_mono_r; lia).
          assert (Hstep0 : (2 ^ 20 * 2 ^ 42 <= 2 ^ 21 * 2 ^ 42)%nat)
            by (apply Nat.mul_le_mono; [exact H20 | apply Nat.le_refl]).
          assert (Hstep1 : (2 ^ 21 * 2 ^ 42 <= 3 ^ 14 * (2 ^ 21 * 2 ^ 21))%nat).
          { apply Nat.mul_le_mono.
            - destruct planb_b_anchor_E3_mid as [Ham]. exact Ham.
            - replace 42%nat with (21 + 21)%nat by (vm_compute; reflexivity).
              rewrite Nat.pow_add_r. apply Nat.le_refl. }
          assert (Hstep2 : (3 ^ 14 * (2 ^ 21 * 2 ^ 21) <= 3 ^ 14 * (q * q))%nat)
            by (apply Nat.mul_le_mono_l; exact Hqq).
          apply (Nat.le_trans _ (2 ^ 28 * (2 ^ 21 * 2 ^ 42))).
          { apply Nat.mul_le_mono_l. exact Hstep0. }
          apply (Nat.le_trans _ (2 ^ 28 * (3 ^ 14 * (2 ^ 21 * 2 ^ 21)))).
          { apply Nat.mul_le_mono_l. exact Hstep1. }
          apply (Nat.le_trans _ (2 ^ 28 * (3 ^ 14 * (q * q)))).
          { apply Nat.mul_le_mono_l. exact Hstep2. }
          rewrite Nat.mul_assoc. apply Nat.le_refl. }
        replace (q ^ 20)%nat with (q ^ 2 * q ^ 18)%nat
          by (rewrite <- (Nat.pow_add_r q 2 18); f_equal;
              vm_compute; reflexivity).
        assert (Hrq : (q ^ 18 * (2 ^ 28 * 3 ^ 14 * (q * q))
                       = 2 ^ 28 * 3 ^ 14 * (q ^ 2 * q ^ 18))%nat).
        { replace (q ^ 2)%nat with (q * q)%nat
            by (change (q ^ 2)%nat with (q ^ (1 + 1))%nat;
                rewrite Nat.pow_add_r; rewrite !Nat.pow_1_r; reflexivity).
          rewrite Nat.mul_assoc.
          rewrite (Nat.mul_comm (q ^ 18) (2 ^ 28 * 3 ^ 14)).
          rewrite <- Nat.mul_assoc.
          rewrite (Nat.mul_comm (q ^ 18) (q * q)).
          reflexivity. }
        apply (Nat.le_trans _ (q ^ 18 * (2 ^ 28 * 3 ^ 14 * (q * q)))).
        { apply Nat.mul_le_mono; [apply Nat.le_refl | exact Hkey]. }
        rewrite Hrq. apply Nat.le_refl.
    - (* case below 2^20: the shifted witness is at most 12 *)
      assert (Hl19 : (Nat.log2 q < 20)%nat).
      { destruct (Nat.log2_lt_pow2 q 20 Hq1) as [Hiff _].
        apply Hiff. exact Hsmall. }
      assert (Hd : (Nat.log2 q + 2
                    = 2 * Nat.div2 (Nat.log2 q + 2)
                    + Nat.b2n (Nat.odd (Nat.log2 q + 2)))%nat)
        by apply Nat.div2_odd.
      assert (Hb : (Nat.b2n (Nat.odd (Nat.log2 q + 2)) <= 1)%nat).
      { destruct (Nat.odd (Nat.log2 q + 2)); cbn; lia. }
      assert (Hs12 : (S (planb_b_nlo q) <= 12)%nat) by lia.
      apply (Nat.le_trans _ (2 ^ 432)).
      + apply Nat.pow_le_mono_r; lia.
      + replace 432%nat with (28 + 404)%nat by (vm_compute; reflexivity).
        rewrite Nat.pow_add_r.
        (* re-associate the right side first: the flat product form      *)
        (* defeats the unifier here (stack overflow at the deep numerals)*)
        rewrite <- Nat.mul_assoc.
        apply Nat.mul_le_mono; [apply Nat.le_refl | exact Hr2]. }
  pose proof (proj1 (Nat2Z.inj_le _ _) Hnat) as HZ.
  repeat rewrite Nat2Z.inj_mul in HZ.
  repeat rewrite Nat2Z.inj_pow in HZ.
  change (Z.of_nat 2) with 2%Z in HZ.
  change (Z.of_nat 28) with 28%Z in HZ.
  change (Z.of_nat 3) with 3%Z in HZ.
  change (Z.of_nat 14) with 14%Z in HZ.
  assert (Hz36 : (Z.of_nat (36 * S (planb_b_nlo q))
                  = Z.of_nat (18 * S (planb_b_nlo q))
                    + Z.of_nat (18 * S (planb_b_nlo q)))%Z).
  { replace (36 * S (planb_b_nlo q))%nat
      with ((18 * S (planb_b_nlo q)) + (18 * S (planb_b_nlo q)))%nat
      by lia.
    apply Nat2Z.inj_add. }
  rewrite Hz36 in HZ.
  rewrite Z.pow_add_r in HZ by lia.
  assert (Hkappa : (35831808 ^ 2 = 2 ^ 28 * 3 ^ 14)%Z)
    by (vm_compute; reflexivity).
  rewrite <- Hkappa in HZ.
  apply piu_mu_QleT_i.
  unfold piu_mu_epos.
  change (Z.of_nat (18 + 2)) with (Z.of_nat 20).
  rewrite (Hsq (2 ^ Z.of_nat (18 * S (planb_b_nlo q)))%Z).
  change (Qpower (35831808 # 1)%Q (Z.of_nat 2))
    with (inject_Z (35831808 ^ 2)%Z).
  rewrite <- (Hpow (Z.of_nat q) 20%nat ltac:(lia)).
  rewrite <- (Hmul (35831808 ^ 2)%Z ((Z.of_nat q) ^ Z.of_nat 20)%Z).
  destruct (piu_mu_Zle_Qle
              (2 ^ Z.of_nat (18 * S (planb_b_nlo q))
               * 2 ^ Z.of_nat (18 * S (planb_b_nlo q)))%Z
              (35831808 ^ 2 * (Z.of_nat q) ^ Z.of_nat 20)%Z HZ) as [HQ].
  exact HQ.
Defined.

(* ================================================================== *)
(* Section 4. The prescribed band tables, the verbatim endpoint and    *)
(*            adjacency criteria, the per-band reduced pairs and       *)
(*            their boolean certificate faces.                         *)
(* ================================================================== *)

(* The prescribed band lower endpoints lo_k, k = 1..11; outside the    *)
(* table domain the function returns 0 and no claim is made.           *)
Definition planb5_forced_blo : nat -> nat :=
  fun k =>
    match k with
    | S k' => nth k' [1%nat; 3%nat; 9%nat; 33%nat; 129%nat; 513%nat;
                      2049%nat; 8193%nat; 32769%nat; 131073%nat;
                      524289%nat] 0%nat
    | _ => 0%nat
    end.

(* The prescribed band upper endpoints hi_k, k = 1..11.                *)
Definition planb5_forced_bhi : nat -> nat :=
  fun k =>
    match k with
    | S k' => nth k' [2%nat; 7%nat; 25%nat; 89%nat; 313%nat; 1090%nat;
                      3796%nat; 13220%nat; 46037%nat; 160312%nat;
                      558240%nat] 0%nat
    | _ => 0%nat
    end.

(* The q3min table k = 1..12: the least q with 3^14 * q^20 >=          *)
(* 2^(36*k - 28), the limb-3 floor of the F-extended interval k; the   *)
(* entry q3min(12) = 558241 closes the top of the range [1, 558240].   *)
Definition planb5_forced_q3m : nat -> nat :=
  fun k =>
    match k with
    | S k' => nth k' [1%nat; 3%nat; 8%nat; 26%nat; 90%nat; 314%nat;
                      1091%nat; 3797%nat; 13221%nat; 46038%nat;
                      160313%nat; 558241%nat] 0%nat
    | _ => 0%nat
    end.

(* Item (a) header criterion: the eleven band endpoint pairs verbatim, *)
(* as a boolean face over the tables.                                  *)
Definition planb5_forced_band_endpoints_check : bool :=
  (Nat.eqb (planb5_forced_blo 1) 1) && (Nat.eqb (planb5_forced_bhi 1) 2) &&
  (Nat.eqb (planb5_forced_blo 2) 3) && (Nat.eqb (planb5_forced_bhi 2) 7) &&
  (Nat.eqb (planb5_forced_blo 3) 9) && (Nat.eqb (planb5_forced_bhi 3) 25) &&
  (Nat.eqb (planb5_forced_blo 4) 33) && (Nat.eqb (planb5_forced_bhi 4) 89) &&
  (Nat.eqb (planb5_forced_blo 5) 129) && (Nat.eqb (planb5_forced_bhi 5) 313) &&
  (Nat.eqb (planb5_forced_blo 6) 513) && (Nat.eqb (planb5_forced_bhi 6) 1090) &&
  (Nat.eqb (planb5_forced_blo 7) 2049) && (Nat.eqb (planb5_forced_bhi 7) 3796) &&
  (Nat.eqb (planb5_forced_blo 8) 8193) && (Nat.eqb (planb5_forced_bhi 8) 13220) &&
  (Nat.eqb (planb5_forced_blo 9) 32769) && (Nat.eqb (planb5_forced_bhi 9) 46037) &&
  (Nat.eqb (planb5_forced_blo 10) 131073) && (Nat.eqb (planb5_forced_bhi 10) 160312) &&
  (Nat.eqb (planb5_forced_blo 11) 524289) && (Nat.eqb (planb5_forced_bhi 11) 558240).

Example planb5_forced_band_endpoints_ok :
  leiblw_Id planb5_forced_band_endpoints_check true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* The ten adjacencies of the F-extension tiling: the extended         *)
(* interval k+1 starts exactly one step after the band top hi_k,       *)
(* q3min(k+1) = hi_k + 1 for k = 1..10 (boolean face).                 *)
Definition planb5_forced_adj_check : bool :=
  (Nat.eqb (planb5_forced_q3m 2) (planb5_forced_bhi 1 + 1)) &&
  (Nat.eqb (planb5_forced_q3m 3) (planb5_forced_bhi 2 + 1)) &&
  (Nat.eqb (planb5_forced_q3m 4) (planb5_forced_bhi 3 + 1)) &&
  (Nat.eqb (planb5_forced_q3m 5) (planb5_forced_bhi 4 + 1)) &&
  (Nat.eqb (planb5_forced_q3m 6) (planb5_forced_bhi 5 + 1)) &&
  (Nat.eqb (planb5_forced_q3m 7) (planb5_forced_bhi 6 + 1)) &&
  (Nat.eqb (planb5_forced_q3m 8) (planb5_forced_bhi 7 + 1)) &&
  (Nat.eqb (planb5_forced_q3m 9) (planb5_forced_bhi 8 + 1)) &&
  (Nat.eqb (planb5_forced_q3m 10) (planb5_forced_bhi 9 + 1)) &&
  (Nat.eqb (planb5_forced_q3m 11) (planb5_forced_bhi 10 + 1)).

Example planb5_forced_adj_ok : leiblw_Id planb5_forced_adj_check true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* The top entry of the q3min table: 558241, one step past the range   *)
(* end 558240 (the limb-3 face at n = 12 needs q >= 558241, so the     *)
(* forced route ends exactly at the prescribed top).                   *)
Example planb5_forced_q3m_top :
  leiblw_Id (Nat.eqb (planb5_forced_q3m 12) 558241) true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* The per-band gcd d_k = gcd(|A_k|, |B_k|), k = 1..11.                *)
Definition planb5_forced_dk : nat -> Z :=
  fun k =>
    match k with
    | S k' => nth k' [8%Z; 32%Z; 2240%Z; 352%Z; 2688%Z; 32%Z; 160%Z;
                      17600%Z; 30464%Z; 512%Z; 128%Z] 0%Z
    | _ => 0%Z
    end.

(* The reduced numerator pair g_k = A_k / d_k (signed), k = 1..11.     *)
Definition planb5_forced_gk : nat -> Z :=
  fun k =>
    match k with
    | S k' => nth k' [2818%Z; 96188954%Z; 202909760012%Z;
                      11363042315305984%Z; 16454631467853697072832%Z;
                      7210732800456956809618314752%Z;
                      8419827893461487859350600476672%Z;
                      3869345558286928574831731815957397504%Z;
                      8806829371930926381963609226384365961216%Z;
                      2644791314655510283632140858092780624217325568%Z;
                      13880603067623515419652591507363337279452871413465088%Z] 0%Z
    | _ => 0%Z
    end.

(* The reduced denominator pair h_k = B_k / d_k (signed), k = 1..11;   *)
(* the size value is |h_k| = |B_k| / gcd(|A_k|, |B_k|).                *)
Definition planb5_forced_hk : nat -> Z :=
  fun k =>
    match k with
    | S k' => nth k' [(-897)%Z; (-30617895)%Z; (-64588182615)%Z;
                      (-3616968706086645)%Z; (-5237671869728730747315)%Z;
                      (-2295247537015180093651920615)%Z;
                      (-2680114458454832168671987059975)%Z;
                      (-1231650944264068208514063627819193845)%Z;
                      (-2803300855019397860902949284200418731975)%Z;
                      (-841863222347873579452565675390633469475782825)%Z;
                      (-4418333182617616843296580418075545009457503490032575)%Z] 0%Z
    | _ => 0%Z
    end.

(* The per-band reduced-pair certificate: the signed splits            *)
(* A_k = d_k * g_k and B_k = d_k * h_k, the coprimality                *)
(* gcd(g_k, h_k) = 1 of the reduced pair, the size criterion           *)
(* hi_k < |h_k| (the reduced size value dominates the band top), and   *)
(* the positivity of d_k.                                              *)
Definition planb5_forced_band_ok (k : nat) : bool :=
  (Z.eqb (planb3_g1_A k) (planb5_forced_dk k * planb5_forced_gk k)) &&
  (Z.eqb (planb3_g1_B k) (planb5_forced_dk k * planb5_forced_hk k)) &&
  (Z.eqb (Z.gcd (planb5_forced_gk k) (planb5_forced_hk k)) 1) &&
  (Z.ltb (Z.of_nat (planb5_forced_bhi k)) (Z.abs (planb5_forced_hk k))) &&
  (Z.ltb 0 (planb5_forced_dk k)).

(* The per-band extractor: the certificate holds at every band index   *)
(* 1..11 (one machine check per concrete index).                       *)
Lemma planb5_forced_band_ok_at : forall k : nat,
  piu_mu_NleT 1 k ->
  piu_mu_NleT k 11 ->
  leiblw_Id (planb5_forced_band_ok k) true.
Proof.
  intros k Hk1 Hk2. destruct Hk1 as [Hk1]. destruct Hk2 as [Hk2].
  assert (Heq : planb5_forced_band_ok k = true).
  { destruct k as [|[|[|[|[|[|[|[|[|[|[|[|k']]]]]]]]]]]]; try lia;
      vm_compute; reflexivity. }
  apply leiblw_id_eq. exact Heq.
Defined.

(* The all-bands certificate: the eleven per-band checks concatenated. *)
Example planb5_forced_band_ok_all :
  leiblw_Id (planb5_forced_band_ok 1 && planb5_forced_band_ok 2 &&
             planb5_forced_band_ok 3 && planb5_forced_band_ok 4 &&
             planb5_forced_band_ok 5 && planb5_forced_band_ok 6 &&
             planb5_forced_band_ok 7 && planb5_forced_band_ok 8 &&
             planb5_forced_band_ok 9 && planb5_forced_band_ok 10 &&
             planb5_forced_band_ok 11)%bool true.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

(* The band-top Z face for limb 1: 2*hi_k <= 2^(2*k), boolean form.    *)
Lemma planb5_forced_limb1Z_ok : forall k : nat,
  piu_mu_NleT 1 k ->
  piu_mu_NleT k 11 ->
  leiblw_Id (Z.leb (Z.of_nat (2 * planb5_forced_bhi k))
              (2 ^ Z.of_nat (2 * k))) true.
Proof.
  intros k Hk1 Hk2. destruct Hk1 as [Hk1]. destruct Hk2 as [Hk2].
  assert (Heq : (Z.of_nat (2 * planb5_forced_bhi k) <=?
                 2 ^ Z.of_nat (2 * k))%Z = true).
  { destruct k as [|[|[|[|[|[|[|[|[|[|[|[|k']]]]]]]]]]]]; try lia;
      vm_compute; reflexivity. }
  apply leiblw_id_eq. exact Heq.
Defined.

(* The band-bottom Z face for limb 3 at the q3min floor:               *)
(* 2^(18*k) * 2^(18*k) <= 2^28 * 3^14 * q3min(k)^20, boolean form.     *)
Lemma planb5_forced_limb3Z_ok : forall k : nat,
  piu_mu_NleT 1 k ->
  piu_mu_NleT k 11 ->
  leiblw_Id (Z.leb (2 ^ Z.of_nat (18 * k) * 2 ^ Z.of_nat (18 * k))
              (35831808 ^ 2 * Z.of_nat (planb5_forced_q3m k) ^ Z.of_nat 20)) true.
Proof.
  intros k Hk1 Hk2. destruct Hk1 as [Hk1]. destruct Hk2 as [Hk2].
  assert (Heq : (2 ^ Z.of_nat (18 * k) * 2 ^ Z.of_nat (18 * k) <=?
                 35831808 ^ 2 * Z.of_nat (planb5_forced_q3m k) ^ Z.of_nat 20)%Z
                = true).
  { destruct k as [|[|[|[|[|[|[|[|[|[|[|[|k']]]]]]]]]]]]; try lia;
      vm_compute; reflexivity. }
  apply leiblw_id_eq. exact Heq.
Defined.

(* The prescribed-bottom Z face for limb 3 at lo_k: the same face at   *)
(* the band lower endpoint, boolean form.                              *)
Lemma planb5_forced_limb3Zlo_ok : forall k : nat,
  piu_mu_NleT 1 k ->
  piu_mu_NleT k 11 ->
  leiblw_Id (Z.leb (2 ^ Z.of_nat (18 * k) * 2 ^ Z.of_nat (18 * k))
              (35831808 ^ 2 * Z.of_nat (planb5_forced_blo k) ^ Z.of_nat 20)) true.
Proof.
  intros k Hk1 Hk2. destruct Hk1 as [Hk1]. destruct Hk2 as [Hk2].
  assert (Heq : (2 ^ Z.of_nat (18 * k) * 2 ^ Z.of_nat (18 * k) <=?
                 35831808 ^ 2 * Z.of_nat (planb5_forced_blo k) ^ Z.of_nat 20)%Z
                = true).
  { destruct k as [|[|[|[|[|[|[|[|[|[|[|[|k']]]]]]]]]]]]; try lia;
      vm_compute; reflexivity. }
  apply leiblw_id_eq. exact Heq.
Defined.

(* ================================================================== *)
(* Section 5. The eleven window-end faces at the band endpoints:       *)
(*            the limb-1 slot face at the band top hi_k and the        *)
(*            limb-3 slot face at the band bottom lo_k, per band,      *)
(*            all literals, piu_mu_and2-carried.                       *)
(* ================================================================== *)

Example planb5_forced_N1_1 : piu_mu_and2
  (piu_mu_QleT (inject_Z (Z.of_nat (2 * 2))) (piu_mu_epos (2 * 1)))
  (piu_mu_QleT (Qpower (piu_mu_epos (18 * 1)) (Z.of_nat 2))
    (Qpower (35831808 # 1)%Q (Z.of_nat 2)
     * Qpower (inject_Z (Z.of_nat 1)) (Z.of_nat (18 + 2)))%Q).
Proof.
  apply piu_mu_and2_i.
  - unfold piu_mu_epos. apply piu_mu_Zle_Qle. vm_compute. easy.
  - apply piu_mu_QleT_i. unfold piu_mu_epos. vm_compute. easy.
Defined.

Example planb5_forced_N1_2 : piu_mu_and2
  (piu_mu_QleT (inject_Z (Z.of_nat (2 * 7))) (piu_mu_epos (2 * 2)))
  (piu_mu_QleT (Qpower (piu_mu_epos (18 * 2)) (Z.of_nat 2))
    (Qpower (35831808 # 1)%Q (Z.of_nat 2)
     * Qpower (inject_Z (Z.of_nat 3)) (Z.of_nat (18 + 2)))%Q).
Proof.
  apply piu_mu_and2_i.
  - unfold piu_mu_epos. apply piu_mu_Zle_Qle. vm_compute. easy.
  - apply piu_mu_QleT_i. unfold piu_mu_epos. vm_compute. easy.
Defined.

Example planb5_forced_N1_3 : piu_mu_and2
  (piu_mu_QleT (inject_Z (Z.of_nat (2 * 25))) (piu_mu_epos (2 * 3)))
  (piu_mu_QleT (Qpower (piu_mu_epos (18 * 3)) (Z.of_nat 2))
    (Qpower (35831808 # 1)%Q (Z.of_nat 2)
     * Qpower (inject_Z (Z.of_nat 9)) (Z.of_nat (18 + 2)))%Q).
Proof.
  apply piu_mu_and2_i.
  - unfold piu_mu_epos. apply piu_mu_Zle_Qle. vm_compute. easy.
  - apply piu_mu_QleT_i. unfold piu_mu_epos. vm_compute. easy.
Defined.

Example planb5_forced_N1_4 : piu_mu_and2
  (piu_mu_QleT (inject_Z (Z.of_nat (2 * 89))) (piu_mu_epos (2 * 4)))
  (piu_mu_QleT (Qpower (piu_mu_epos (18 * 4)) (Z.of_nat 2))
    (Qpower (35831808 # 1)%Q (Z.of_nat 2)
     * Qpower (inject_Z (Z.of_nat 33)) (Z.of_nat (18 + 2)))%Q).
Proof.
  apply piu_mu_and2_i.
  - unfold piu_mu_epos. apply piu_mu_Zle_Qle. vm_compute. easy.
  - apply piu_mu_QleT_i. unfold piu_mu_epos. vm_compute. easy.
Defined.

Example planb5_forced_N1_5 : piu_mu_and2
  (piu_mu_QleT (inject_Z (Z.of_nat (2 * 313))) (piu_mu_epos (2 * 5)))
  (piu_mu_QleT (Qpower (piu_mu_epos (18 * 5)) (Z.of_nat 2))
    (Qpower (35831808 # 1)%Q (Z.of_nat 2)
     * Qpower (inject_Z (Z.of_nat 129)) (Z.of_nat (18 + 2)))%Q).
Proof.
  apply piu_mu_and2_i.
  - unfold piu_mu_epos. apply piu_mu_Zle_Qle. vm_compute. easy.
  - apply piu_mu_QleT_i. unfold piu_mu_epos. vm_compute. easy.
Defined.

Example planb5_forced_N1_6 : piu_mu_and2
  (piu_mu_QleT (inject_Z (Z.of_nat (2 * 1090))) (piu_mu_epos (2 * 6)))
  (piu_mu_QleT (Qpower (piu_mu_epos (18 * 6)) (Z.of_nat 2))
    (Qpower (35831808 # 1)%Q (Z.of_nat 2)
     * Qpower (inject_Z (Z.of_nat 513)) (Z.of_nat (18 + 2)))%Q).
Proof.
  apply piu_mu_and2_i.
  - unfold piu_mu_epos. apply piu_mu_Zle_Qle. vm_compute. easy.
  - apply piu_mu_QleT_i. unfold piu_mu_epos. vm_compute. easy.
Defined.

Example planb5_forced_N1_7 : piu_mu_and2
  (piu_mu_QleT (inject_Z (Z.of_nat (2 * 3796))) (piu_mu_epos (2 * 7)))
  (piu_mu_QleT (Qpower (piu_mu_epos (18 * 7)) (Z.of_nat 2))
    (Qpower (35831808 # 1)%Q (Z.of_nat 2)
     * Qpower (inject_Z (Z.of_nat 2049)) (Z.of_nat (18 + 2)))%Q).
Proof.
  apply piu_mu_and2_i.
  - unfold piu_mu_epos. apply piu_mu_Zle_Qle. vm_compute. easy.
  - apply piu_mu_QleT_i. unfold piu_mu_epos. vm_compute. easy.
Defined.

Example planb5_forced_N1_8 : piu_mu_and2
  (piu_mu_QleT (inject_Z (Z.of_nat (2 * 13220))) (piu_mu_epos (2 * 8)))
  (piu_mu_QleT (Qpower (piu_mu_epos (18 * 8)) (Z.of_nat 2))
    (Qpower (35831808 # 1)%Q (Z.of_nat 2)
     * Qpower (inject_Z (Z.of_nat 8193)) (Z.of_nat (18 + 2)))%Q).
Proof.
  apply piu_mu_and2_i.
  - unfold piu_mu_epos. apply piu_mu_Zle_Qle. vm_compute. easy.
  - apply piu_mu_QleT_i. unfold piu_mu_epos. vm_compute. easy.
Defined.

Example planb5_forced_N1_9 : piu_mu_and2
  (piu_mu_QleT (inject_Z (Z.of_nat (2 * 46037))) (piu_mu_epos (2 * 9)))
  (piu_mu_QleT (Qpower (piu_mu_epos (18 * 9)) (Z.of_nat 2))
    (Qpower (35831808 # 1)%Q (Z.of_nat 2)
     * Qpower (inject_Z (Z.of_nat 32769)) (Z.of_nat (18 + 2)))%Q).
Proof.
  apply piu_mu_and2_i.
  - unfold piu_mu_epos. apply piu_mu_Zle_Qle. vm_compute. easy.
  - apply piu_mu_QleT_i. unfold piu_mu_epos. vm_compute. easy.
Defined.

Example planb5_forced_N1_10 : piu_mu_and2
  (piu_mu_QleT (inject_Z (Z.of_nat (2 * 160312))) (piu_mu_epos (2 * 10)))
  (piu_mu_QleT (Qpower (piu_mu_epos (18 * 10)) (Z.of_nat 2))
    (Qpower (35831808 # 1)%Q (Z.of_nat 2)
     * Qpower (inject_Z (Z.of_nat 131073)) (Z.of_nat (18 + 2)))%Q).
Proof.
  apply piu_mu_and2_i.
  - unfold piu_mu_epos. apply piu_mu_Zle_Qle. vm_compute. easy.
  - apply piu_mu_QleT_i. unfold piu_mu_epos. vm_compute. easy.
Defined.

Example planb5_forced_N1_11 : piu_mu_and2
  (piu_mu_QleT (inject_Z (Z.of_nat (2 * 558240))) (piu_mu_epos (2 * 11)))
  (piu_mu_QleT (Qpower (piu_mu_epos (18 * 11)) (Z.of_nat 2))
    (Qpower (35831808 # 1)%Q (Z.of_nat 2)
     * Qpower (inject_Z (Z.of_nat 524289)) (Z.of_nat (18 + 2)))%Q).
Proof.
  apply piu_mu_and2_i.
  - unfold piu_mu_epos. apply piu_mu_Zle_Qle. vm_compute. easy.
  - apply piu_mu_QleT_i. unfold piu_mu_epos. vm_compute. easy.
Defined.

(* ================================================================== *)
(* Section 6. The F-extension tiling and the forced escape theorem:    *)
(*            the eleven extended intervals [q3min(k), hi_k] tile      *)
(*            [1, 558240]; zero premises, zero dodge.                  *)
(* ================================================================== *)

(* The generic interval witness: at band index k with the table values  *)
(* vlo = q3min(k) and vhi = hi_k, every q with vlo <= q <= vhi admits   *)
(* the full three-limb witness n = k.  Limb 1 comes from the band-top   *)
(* face and q <= vhi; limb 2 from the coprime forced chain at the       *)
(* reduced pair (g_k, h_k), scaled by d_k - the chain (b divides a*q,   *)
(* the Gauss theorem with gcd b a = 1 gives b | q, hence |b| <= q,      *)
(* contradicting q < |b|) lives as a proof-internal assertion; limb 3   *)
(* from the q3min floor face and the pow monotonicity vlo^20 <= q^20.   *)
Lemma planb5_forced_witness : forall (k vlo vhi : nat) (p : Z) (q : nat),
  (1 <= k <= 11)%nat ->
  (1 <= q)%nat ->
  planb5_forced_band_ok k = true ->
  planb5_forced_q3m k = vlo%nat ->
  planb5_forced_bhi k = vhi%nat ->
  (vlo <= q)%nat ->
  (q <= vhi)%nat ->
  sigT (fun n : nat => piu_mu_and3
    (piu_mu_QleT (inject_Z (Z.of_nat (2 * q))) (piu_mu_epos (2 * n)))
    (piu_mu_ZleT 1 (Z.abs (planb3_g1_A n * Z.of_nat q + planb3_g1_B n * p)))
    (piu_mu_QleT (Qpower (piu_mu_epos (18 * n)) (Z.of_nat 2))
      (Qpower (35831808 # 1)%Q (Z.of_nat 2)
       * Qpower (inject_Z (Z.of_nat q)) (Z.of_nat (18 + 2)))%Q)).
Proof.
  intros k vlo vhi p q Hk Hq1 Hok Hqlo Hbhi Hlo Hhi.
  assert (Hmul : forall x y : Z, inject_Z (x * y) == inject_Z x * inject_Z y)
    by (intros x y; unfold inject_Z, Qmult, Qeq; cbn; ring).
  assert (Hsq : forall z : Z, Qpower (inject_Z z) (Z.of_nat 2) == inject_Z (z * z))
    by (intros z; unfold inject_Z, Qpower, Qeq; cbn; ring).
  assert (Hpow : forall (z : Z) (k0 : nat), (0 < z)%Z ->
                 inject_Z (z ^ Z.of_nat k0) == Qpower (inject_Z z) (Z.of_nat k0)).
  { intros z k0 Hz. induction k0 as [|k0 IH].
    - cbn [Z.of_nat]. rewrite Z.pow_0_r, Qpower_0_r. reflexivity.
    - assert (Hne : ~ (inject_Z z == 0)%Q).
      { intro Hc. unfold inject_Z, Qeq in Hc. cbn [Qnum Qden] in Hc. lia. }
      assert (Hs : (Z.of_nat (Datatypes.S k0) = Z.of_nat k0 + 1)%Z) by lia.
      rewrite Hs.
      rewrite Qpower_plus by exact Hne.
      replace (Qpower (inject_Z z) 1) with (inject_Z z) by reflexivity.
      rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r.
      rewrite Hmul. rewrite IH. reflexivity. }
  exists k.
  apply piu_mu_and3_i.
  - (* limb 1: 2*q <= 2^(2*k), from the band-top face and q <= vhi *)
    assert (H1b : (Z.of_nat (2 * planb5_forced_bhi k) <=?
                   2 ^ Z.of_nat (2 * k))%Z = true).
    { destruct (planb5_forced_limb1Z_ok k (piu_mu_NleT_i 1 k ltac:(lia))
                  (piu_mu_NleT_i k 11 ltac:(lia))).
      reflexivity. }
    pose proof (proj1 (Z.leb_le _ _) H1b) as H1.
    rewrite Hbhi in H1.
    unfold piu_mu_epos. apply piu_mu_Zle_Qle. lia.
  - (* limb 2: the coprime forced chain at the reduced pair, scaled    *)
    (* by d_k through the signed splits.                              *)
    pose proof Hok as Hok5. unfold planb5_forced_band_ok in Hok5.
    repeat rewrite andb_true_iff in Hok5.
    destruct Hok5 as [H12 H45]. destruct H12 as [H123 H4].
    destruct H123 as [H12b H3]. destruct H12b as [H1e H2e].
    assert (HsA : (planb3_g1_A k = planb5_forced_dk k * planb5_forced_gk k)%Z)
      by (apply (proj1 (Z.eqb_eq _ _)); exact H1e).
    assert (HsB : (planb3_g1_B k = planb5_forced_dk k * planb5_forced_hk k)%Z)
      by (apply (proj1 (Z.eqb_eq _ _)); exact H2e).
    assert (Hcop : (Z.gcd (planb5_forced_gk k) (planb5_forced_hk k) = 1)%Z)
      by (apply (proj1 (Z.eqb_eq _ _)); exact H3).
    rewrite Hbhi in H4.
    assert (Hsize : (Z.of_nat vhi < Z.abs (planb5_forced_hk k))%Z)
      by (apply (proj1 (Z.ltb_lt _ _)); exact H4).
    assert (Hdp : (0 < planb5_forced_dk k)%Z)
      by (apply (proj1 (Z.ltb_lt _ _)); exact H45).
    assert (Hhne : (planb5_forced_hk k <> 0)%Z).
    { intro Hzz.
      assert (Habs0 : (Z.abs (planb5_forced_hk k) = 0)%Z)
        by (rewrite Hzz; reflexivity).
      rewrite Habs0 in Hsize. lia. }
    assert (Hlt2 : (Z.of_nat q < Z.abs (planb5_forced_hk k))%Z) by lia.
    assert (Hl2 : (1 <= Z.abs (planb5_forced_gk k * Z.of_nat q
                     + planb5_forced_hk k * p))%Z).
    { (* the coprime forced chain *)
      pose proof Hcop as Hcop2. rewrite Z.gcd_comm in Hcop2.
      destruct (Z.eq_dec (planb5_forced_gk k * Z.of_nat q
                          + planb5_forced_hk k * p) 0) as [H0 | Hne0].
      - (* the vanishing case is impossible: the divisibility chain *)
        exfalso.
        assert (Hdiv : Z.divide (planb5_forced_hk k)
                         (planb5_forced_gk k * Z.of_nat q)).
        { exists (-p)%Z.
          assert (Haux : (planb5_forced_hk k * p
                          + (-p) * planb5_forced_hk k = 0)%Z) by ring.
          lia. }
        destruct (Z.gauss (planb5_forced_hk k) (planb5_forced_gk k)
                    (Z.of_nat q) Hdiv Hcop2) as [z Hz].
        assert (Hz0 : (z <> 0)%Z).
        { intro Hzz. rewrite Hzz in Hz. rewrite Z.mul_0_l in Hz. lia. }
        assert (Habsz : (1 <= Z.abs z)%Z).
        { destruct (Z.le_gt_cases 0 z) as [Hpos | Hneg].
          - rewrite Z.abs_eq by lia. lia.
          - rewrite Z.abs_neq by lia. lia. }
        assert (Habsb : (1 <= Z.abs (planb5_forced_hk k))%Z).
        { destruct (Z.le_gt_cases 0 (planb5_forced_hk k)) as [Hpos | Hneg].
          - rewrite Z.abs_eq by lia. lia.
          - rewrite Z.abs_neq by lia. lia. }
        assert (Habsq : (Z.abs (Z.of_nat q)
                         = Z.abs z * Z.abs (planb5_forced_hk k))%Z).
        { rewrite <- Z.abs_mul. rewrite Hz. reflexivity. }
        pose proof (Z.abs_eq (Z.of_nat q) ltac:(lia)) as Hqpos.
        pose proof (Z.mul_le_mono_nonneg 1 (Z.abs z)
                      (Z.abs (planb5_forced_hk k))
                      (Z.abs (planb5_forced_hk k))
                      ltac:(lia) ltac:(lia)
                      ltac:(apply Z.abs_nonneg) ltac:(lia)) as Hge.
        rewrite Z.mul_1_l in Hge.
        rewrite <- Hqpos in Hlt2.
        rewrite Habsq in Hlt2.
        lia.
      - (* the nonvanishing case: the absolute value is at least 1 *)
        destruct (Z.le_gt_cases 0 (planb5_forced_gk k * Z.of_nat q
                                   + planb5_forced_hk k * p))
          as [Hpos | Hneg].
        + rewrite Z.abs_eq by lia. lia.
        + rewrite Z.abs_neq by lia. lia. }
    apply piu_mu_ZleT_i.
    assert (Hfact : (planb3_g1_A k * Z.of_nat q + planb3_g1_B k * p
                     = planb5_forced_dk k * (planb5_forced_gk k * Z.of_nat q
                        + planb5_forced_hk k * p))%Z)
      by (rewrite HsA, HsB; ring).
    rewrite Hfact, Z.abs_mul.
    rewrite (Z.abs_eq (planb5_forced_dk k)) by lia.
    assert (Hfin : (1 <= planb5_forced_dk k
                     * Z.abs (planb5_forced_gk k * Z.of_nat q
                        + planb5_forced_hk k * p))%Z).
    { pose proof (Z.mul_le_mono_nonneg 1
                    (Z.abs (planb5_forced_gk k * Z.of_nat q
                       + planb5_forced_hk k * p))
                    (planb5_forced_dk k) (planb5_forced_dk k)
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hm.
      rewrite Z.mul_1_l in Hm.
      rewrite (Z.mul_comm (Z.abs (planb5_forced_gk k * Z.of_nat q
                  + planb5_forced_hk k * p)) (planb5_forced_dk k)) in Hm.
      lia. }
    exact Hfin.
  - (* limb 3: the q3min floor face and the pow monotonicity to q *)
    assert (H3b : (2 ^ Z.of_nat (18 * k) * 2 ^ Z.of_nat (18 * k) <=?
                   35831808 ^ 2 * Z.of_nat (planb5_forced_q3m k) ^ Z.of_nat 20)%Z
                  = true).
    { destruct (planb5_forced_limb3Z_ok k (piu_mu_NleT_i 1 k ltac:(lia))
                  (piu_mu_NleT_i k 11 ltac:(lia))).
      reflexivity. }
    pose proof (proj1 (Z.leb_le _ _) H3b) as H3c.
    rewrite Hqlo in H3c.
    pose proof (Nat.pow_le_mono_l vlo q 20%nat ltac:(lia)) as Hmono.
    pose proof (proj1 (Nat2Z.inj_le _ _) Hmono) as HmonoZ.
    rewrite !Nat2Z.inj_pow in HmonoZ.
    pose proof (Z.mul_le_mono_nonneg (35831808 ^ 2)%Z (35831808 ^ 2)%Z
                  (Z.of_nat vlo ^ Z.of_nat 20) (Z.of_nat q ^ Z.of_nat 20)
                  ltac:(apply Z.pow_nonneg; lia) ltac:(lia)
                  ltac:(apply Z.pow_nonneg; lia) ltac:(exact HmonoZ)) as HmonoM.
    assert (HZ : (2 ^ Z.of_nat (18 * k) * 2 ^ Z.of_nat (18 * k)
                  <= 35831808 ^ 2 * Z.of_nat q ^ Z.of_nat 20)%Z) by lia.
    apply piu_mu_QleT_i. unfold piu_mu_epos.
    change (Z.of_nat (18 + 2)) with (Z.of_nat 20).
    rewrite (Hsq (2 ^ Z.of_nat (18 * k))%Z).
    change (Qpower (35831808 # 1)%Q (Z.of_nat 2)) with (inject_Z (35831808 ^ 2)%Z).
    rewrite <- (Hpow (Z.of_nat q) 20%nat ltac:(lia)).
    rewrite <- (Hmul (35831808 ^ 2)%Z ((Z.of_nat q) ^ Z.of_nat 20)%Z).
    destruct (piu_mu_Zle_Qle
                (2 ^ Z.of_nat (18 * k) * 2 ^ Z.of_nat (18 * k))%Z
                (35831808 ^ 2 * (Z.of_nat q) ^ Z.of_nat 20)%Z HZ) as [HQ].
    exact HQ.
Defined.

(* The mission theorem: the forced route over the whole bounded range.  *)
(* The eleven extended intervals [q3min(k), hi_k] tile [1, 558240] by   *)
(* the ten adjacencies; q is dispatched by one le_lt_dec cut per        *)
(* boundary and each branch instantiates the interval witness at its    *)
(* band index.  Zero premises beyond the range bound; the dodge         *)
(* determinant is never used.                                           *)
Theorem planb5_esc18_forced : forall (p : Z) (q : nat),
  (1 <= q)%nat -> (q <= 558240)%nat ->
  sigT (fun n : nat => piu_mu_and3
    (piu_mu_QleT (inject_Z (Z.of_nat (2 * q))) (piu_mu_epos (2 * n)))
    (piu_mu_ZleT 1 (Z.abs (planb3_g1_A n * Z.of_nat q + planb3_g1_B n * p)))
    (piu_mu_QleT (Qpower (piu_mu_epos (18 * n)) (Z.of_nat 2))
      (Qpower (35831808 # 1)%Q (Z.of_nat 2)
       * Qpower (inject_Z (Z.of_nat q)) (Z.of_nat (18 + 2)))%Q)).
Proof.
  intros p q Hq1 Hq2.
  destruct (le_lt_dec q 2) as [Hc1 | Hc1].
  - exact (planb5_forced_witness 1%nat 1%nat 2%nat p q
             ltac:(lia) ltac:(lia)
             ltac:(vm_compute; reflexivity)
             ltac:(reflexivity) ltac:(reflexivity)
             ltac:(lia) ltac:(lia)).
  - destruct (le_lt_dec q 7) as [Hc2 | Hc2].
    { exact (planb5_forced_witness 2%nat 3%nat 7%nat p q
               ltac:(lia) ltac:(lia)
               ltac:(vm_compute; reflexivity)
               ltac:(reflexivity) ltac:(reflexivity)
               ltac:(lia) ltac:(lia)). }
    { destruct (le_lt_dec q 25) as [Hc3 | Hc3].
      { exact (planb5_forced_witness 3%nat 8%nat 25%nat p q
                 ltac:(lia) ltac:(lia)
                 ltac:(vm_compute; reflexivity)
                 ltac:(reflexivity) ltac:(reflexivity)
                 ltac:(lia) ltac:(lia)). }
      { destruct (le_lt_dec q 89) as [Hc4 | Hc4].
        { exact (planb5_forced_witness 4%nat 26%nat 89%nat p q
                   ltac:(lia) ltac:(lia)
                   ltac:(vm_compute; reflexivity)
                   ltac:(reflexivity) ltac:(reflexivity)
                   ltac:(lia) ltac:(lia)). }
        { destruct (le_lt_dec q 313) as [Hc5 | Hc5].
          { exact (planb5_forced_witness 5%nat 90%nat 313%nat p q
                     ltac:(lia) ltac:(lia)
                     ltac:(vm_compute; reflexivity)
                     ltac:(reflexivity) ltac:(reflexivity)
                     ltac:(lia) ltac:(lia)). }
          { destruct (le_lt_dec q 1090) as [Hc6 | Hc6].
            { exact (planb5_forced_witness 6%nat 314%nat 1090%nat p q
                       ltac:(lia) ltac:(lia)
                       ltac:(vm_compute; reflexivity)
                       ltac:(reflexivity) ltac:(reflexivity)
                       ltac:(lia) ltac:(lia)). }
            { destruct (le_lt_dec q 3796) as [Hc7 | Hc7].
              { exact (planb5_forced_witness 7%nat 1091%nat 3796%nat p q
                         ltac:(lia) ltac:(lia)
                         ltac:(vm_compute; reflexivity)
                         ltac:(reflexivity) ltac:(reflexivity)
                         ltac:(lia) ltac:(lia)). }
              { destruct (le_lt_dec q 13220) as [Hc8 | Hc8].
                { exact (planb5_forced_witness 8%nat 3797%nat 13220%nat p q
                           ltac:(lia) ltac:(lia)
                           ltac:(vm_compute; reflexivity)
                           ltac:(reflexivity) ltac:(reflexivity)
                           ltac:(lia) ltac:(lia)). }
                { destruct (le_lt_dec q 46037) as [Hc9 | Hc9].
                  { exact (planb5_forced_witness 9%nat 13221%nat 46037%nat p q
                             ltac:(lia) ltac:(lia)
                             ltac:(vm_compute; reflexivity)
                             ltac:(reflexivity) ltac:(reflexivity)
                             ltac:(assert (He : (13221 = S 13220)%nat)
                                     by (vm_compute; reflexivity);
                                 rewrite He; exact Hc8)
                             ltac:(lia)). }
                  { destruct (le_lt_dec q 160312) as [Hc10 | Hc10].
                    { exact (planb5_forced_witness 10%nat 46038%nat 160312%nat p q
                               ltac:(lia) ltac:(lia)
                               ltac:(vm_compute; reflexivity)
                               ltac:(reflexivity) ltac:(reflexivity)
                               ltac:(assert (He : (46038 = S 46037)%nat)
                                       by (vm_compute; reflexivity);
                                   rewrite He; exact Hc9)
                               ltac:(lia)). }
                    { exact (planb5_forced_witness 11%nat 160313%nat 558240%nat p q
                               ltac:(lia) ltac:(lia)
                               ltac:(vm_compute; reflexivity)
                               ltac:(reflexivity) ltac:(reflexivity)
                               ltac:(assert (He : (160313 = S 160312)%nat)
                                       by (vm_compute; reflexivity);
                                   rewrite He; exact Hc10)
                               ltac:(lia)). } } } } } } } } }
Qed.

(* ================================================================== *)
(* Section 7. The two-layer dodge chain and the route faces: the       *)
(*            Z.eqb selection function, the same-index reduction to    *)
(*            the sigT witness, and the global dispatch.               *)
(* ================================================================== *)

(* The same-index selection function m = if Z.eqb (A n * Z.of_nat q +   *)
(* B n * p) 0 then S n else n: when the first indicator vanishes at n   *)
(* the pick steps to S n, otherwise it keeps n.  Transparent by         *)
(* construction.                                                        *)
Definition planb5_esc18_pick (A B : nat -> Z) (p : Z) (q n : nat) : nat :=
  if Z.eqb (A n * Z.of_nat q + B n * p) 0 then S n else n.

(* Tier 1.  The same-index reduction: with the window faces held at     *)
(* both n and S n, the pick index carries the full three-limb escape    *)
(* body - limb 1 at the pick index, the nonzero limb 2 at the pick      *)
(* index via the contrapositive upgrade, limb 3 at the pick index -     *)
(* sigT carried.  The dodge chain lives as proof-internal assertions:   *)
(* the ring identity both indicators zero force q * Delta n = 0, the    *)
(* contrapositive (Delta n nonzero and the first indicator zero force   *)
(* the second nonzero at q >= 1), and the upgrade to the disjunction of  *)
(* the two nonzero indicators.  The Delta slot stays an explicit        *)
(* positional premise - never discharged, never a global assumption.    *)
Lemma planb5_esc18_reduce :
  forall (A B : nat -> Z) (p : Z) (q n : nat),
  (1 <= q)%nat ->
  (A n * B (S n) - A (S n) * B n <> 0)%Z ->
  piu_mu_QleT (inject_Z (Z.of_nat (2 * q))) (piu_mu_epos (2 * n)) ->
  piu_mu_QleT (inject_Z (Z.of_nat (2 * q))) (piu_mu_epos (2 * S n)) ->
  piu_mu_QleT (Qpower (piu_mu_epos (18 * n)) (Z.of_nat 2))
    (Qpower (35831808 # 1)%Q (Z.of_nat 2)
     * Qpower (inject_Z (Z.of_nat q)) (Z.of_nat (18 + 2)))%Q ->
  piu_mu_QleT (Qpower (piu_mu_epos (18 * S n)) (Z.of_nat 2))
    (Qpower (35831808 # 1)%Q (Z.of_nat 2)
     * Qpower (inject_Z (Z.of_nat q)) (Z.of_nat (18 + 2)))%Q ->
  sigT (fun m : nat => piu_mu_and3
    (piu_mu_QleT (inject_Z (Z.of_nat (2 * q))) (piu_mu_epos (2 * m)))
    (piu_mu_ZleT 1 (Z.abs (A m * Z.of_nat q + B m * p)))
    (piu_mu_QleT (Qpower (piu_mu_epos (18 * m)) (Z.of_nat 2))
      (Qpower (35831808 # 1)%Q (Z.of_nat 2)
       * Qpower (inject_Z (Z.of_nat q)) (Z.of_nat (18 + 2)))%Q)).
Proof.
  intros A B p q n Hq Hdelta Hl1n Hl1sn Hl3n Hl3sn.
  assert (Hup : (A n * Z.of_nat q + B n * p <> 0 \/
                 A (S n) * Z.of_nat q + B (S n) * p <> 0)%Z).
  { (* the dodge ring identity and the contrapositive upgrade *)
    assert (Hid : (Z.of_nat q * (A n * B (S n) - A (S n) * B n)
                   = B (S n) * (A n * Z.of_nat q + B n * p)
                     - B n * (A (S n) * Z.of_nat q + B (S n) * p))%Z) by ring.
    destruct (Z.eq_dec (A n * Z.of_nat q + B n * p) 0) as [Hz | Hnz].
    - right. intro H2.
      exfalso.
      assert (Hzero : (Z.of_nat q * (A n * B (S n) - A (S n) * B n) = 0)%Z).
      { rewrite Hid, Hz, H2. ring. }
      apply Z.mul_eq_0 in Hzero.
      destruct Hzero as [Hqz | Hdz].
      + lia.
      + exact (Hdelta Hdz).
    - left. exact Hnz. }
  destruct (Z.eqb_spec (A n * Z.of_nat q + B n * p) 0) as [Hz | Hnz].
  - (* first indicator zero at n: the pick selects S n *)
    exists (planb5_esc18_pick A B p q n).
    assert (Hpick : planb5_esc18_pick A B p q n = S n).
    { unfold planb5_esc18_pick.
      rewrite (proj2 (Z.eqb_eq _ _) Hz). reflexivity. }
    rewrite Hpick.
    apply piu_mu_and3_i.
    + exact Hl1sn.
    + apply piu_mu_ZleT_i.
      destruct Hup as [Hup1 | Hup2].
      * exfalso. exact (Hup1 Hz).
      * destruct (Z.le_gt_cases 0 (A (S n) * Z.of_nat q + B (S n) * p))
          as [Hp | Hn].
        -- rewrite Z.abs_eq by lia. lia.
        -- rewrite Z.abs_neq by lia. lia.
    + exact Hl3sn.
  - (* first indicator nonzero at n: the pick keeps n *)
    exists (planb5_esc18_pick A B p q n).
    assert (Hpick : planb5_esc18_pick A B p q n = n).
    { unfold planb5_esc18_pick.
      rewrite (proj2 (Z.eqb_neq _ _) Hnz). reflexivity. }
    rewrite Hpick.
    apply piu_mu_and3_i.
    + exact Hl1n.
    + apply piu_mu_ZleT_i.
      destruct (Z.le_gt_cases 0 (A n * Z.of_nat q + B n * p)) as [Hp | Hn].
      * rewrite Z.abs_eq by lia. lia.
      * rewrite Z.abs_neq by lia. lia.
    + exact Hl3n.
Defined.

(* Route W.  The window supply face with the Delta slot explicit: for   *)
(* every q above the forced-band top, the Hesc18 escape body at the     *)
(* calibration pair is constructed at the pick index of the window      *)
(* witness pair (nlo q, S (nlo q)).                                     *)
Lemma planb5_esc18_window_route :
  forall (p : Z) (q : nat),
  (558241 <= q)%nat ->
  (planb3_g1_A (planb_b_nlo q) * planb3_g1_B (S (planb_b_nlo q))
   - planb3_g1_A (S (planb_b_nlo q)) * planb3_g1_B (planb_b_nlo q)
   <> 0)%Z ->
  sigT (fun m : nat => piu_mu_and3
    (piu_mu_QleT (inject_Z (Z.of_nat (2 * q))) (piu_mu_epos (2 * m)))
    (piu_mu_ZleT 1 (Z.abs (planb3_g1_A m * Z.of_nat q + planb3_g1_B m * p)))
    (piu_mu_QleT (Qpower (piu_mu_epos (18 * m)) (Z.of_nat 2))
      (Qpower (35831808 # 1)%Q (Z.of_nat 2)
       * Qpower (inject_Z (Z.of_nat q)) (Z.of_nat (18 + 2)))%Q)).
Proof.
  intros p q Hq Hdelta.
  assert (Hq1 : (1 <= q)%nat).
  { apply (Nat.le_trans 1%nat 558241%nat q%nat).
    - assert (He : (558241 = S 558240)%nat) by (vm_compute; reflexivity).
      rewrite He. apply (le_n_S 0%nat 558240%nat). apply Nat.le_0_l.
    - exact Hq. }
  apply (planb5_esc18_reduce planb3_g1_A planb3_g1_B p q (planb_b_nlo q)).
  - exact Hq1.
  - exact Hdelta.
  - exact (planb5_adapt_E1_limb1 q ltac:(exact Hq1)).
  - exact (planb5_esc18_E1p_Q q ltac:(exact Hq1)).
  - exact (planb5_adapt_E3_limb3 q ltac:(exact Hq1)).
  - exact (planb5_esc18_E3p_Q q ltac:(exact Hq)).
Defined.

(* The global dispatch: q within the forced band goes to the closed    *)
(* forced route, q above the band goes to the window route with the    *)
(* Delta slot explicit.  The slot stays a premise of the global face   *)
(* itself - never discharged, never a global assumption.               *)
Theorem planb5_esc18_global :
  forall (p : Z) (q : nat),
  (1 <= q)%nat ->
  (planb3_g1_A (planb_b_nlo q) * planb3_g1_B (S (planb_b_nlo q))
   - planb3_g1_A (S (planb_b_nlo q)) * planb3_g1_B (planb_b_nlo q)
   <> 0)%Z ->
  sigT (fun m : nat => piu_mu_and3
    (piu_mu_QleT (inject_Z (Z.of_nat (2 * q))) (piu_mu_epos (2 * m)))
    (piu_mu_ZleT 1 (Z.abs (planb3_g1_A m * Z.of_nat q + planb3_g1_B m * p)))
    (piu_mu_QleT (Qpower (piu_mu_epos (18 * m)) (Z.of_nat 2))
      (Qpower (35831808 # 1)%Q (Z.of_nat 2)
       * Qpower (inject_Z (Z.of_nat q)) (Z.of_nat (18 + 2)))%Q)).
Proof.
  intros p q Hq Hdelta.
  destruct (le_lt_dec q 558240) as [Hlow | Hhigh].
  - exact (planb5_esc18_forced p q Hq Hlow).
  - assert (Hq6 : (558241 <= q)%nat).
    { assert (He : (558241 = S 558240)%nat) by (vm_compute; reflexivity).
      rewrite He. exact Hhigh. }
    exact (planb5_esc18_window_route p q Hq6 Hdelta).
Defined.

(* ================================================================== *)
(* Assumption audit over every delivered face.                         *)
(* ================================================================== *)

Print Assumptions planb5_adapt_kappa2_pin.
Print Assumptions planb5_adapt_E1_limb1.
Print Assumptions planb5_adapt_E3_limb3.
Print Assumptions planb5_esc18_e558241.
Print Assumptions planb5_esc18_e46038.
Print Assumptions planb5_esc18_e160313.
Print Assumptions planb5_esc18_e13221.
Print Assumptions planb5_esc18_E1p_Q.
Print Assumptions planb5_esc_E3p_diff_z.
Print Assumptions planb5_esc_E3p_noreach_z.
Print Assumptions planb5_esc18_E3p_Q.
Print Assumptions planb5_forced_blo.
Print Assumptions planb5_forced_bhi.
Print Assumptions planb5_forced_q3m.
Print Assumptions planb5_forced_band_endpoints_check.
Print Assumptions planb5_forced_band_endpoints_ok.
Print Assumptions planb5_forced_adj_check.
Print Assumptions planb5_forced_adj_ok.
Print Assumptions planb5_forced_q3m_top.
Print Assumptions planb5_forced_dk.
Print Assumptions planb5_forced_gk.
Print Assumptions planb5_forced_hk.
Print Assumptions planb5_forced_band_ok.
Print Assumptions planb5_forced_band_ok_at.
Print Assumptions planb5_forced_band_ok_all.
Print Assumptions planb5_forced_limb1Z_ok.
Print Assumptions planb5_forced_limb3Z_ok.
Print Assumptions planb5_forced_limb3Zlo_ok.
Print Assumptions planb5_forced_N1_1.
Print Assumptions planb5_forced_N1_2.
Print Assumptions planb5_forced_N1_3.
Print Assumptions planb5_forced_N1_4.
Print Assumptions planb5_forced_N1_5.
Print Assumptions planb5_forced_N1_6.
Print Assumptions planb5_forced_N1_7.
Print Assumptions planb5_forced_N1_8.
Print Assumptions planb5_forced_N1_9.
Print Assumptions planb5_forced_N1_10.
Print Assumptions planb5_forced_N1_11.
Print Assumptions planb5_forced_witness.
Print Assumptions planb5_esc18_forced.
Print Assumptions planb5_esc18_pick.
Print Assumptions planb5_esc18_reduce.
Print Assumptions planb5_esc18_window_route.
Print Assumptions planb5_esc18_global.
