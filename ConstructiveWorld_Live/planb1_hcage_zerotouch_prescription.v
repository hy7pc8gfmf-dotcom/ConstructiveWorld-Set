(* ========================================================================= *)
(* Module   : planb1_hcage_zerotouch_prescription                           *)
(* Mission. Value pins and the cage-free consumption face for a linear-form *)
(*            irrationality-measure bound: exponent chain pinned at sigma = *)
(*            18 with tau = 2 alive (span 20, E = span/tau = 10 exact,      *)
(*            slot 11, kappa = 12^7 = 35831808, c0 = 1/(2*kappa) unchanged; *)
(*            E3_nat (2^(36*n) <= 2^28 * 3^14 * q^20) re-derived over the   *)
(*            lower-edge window witness planb_b_nlo, minimal n with         *)
(*            2*q <= 2^(2*n) (stock witness leaves the sigma = 18 window    *)
(*            at the lone point q = 2); five-premise consumption face       *)
(*            closes to MuBound with Hval supplied directly as an explicit *)
(*            premise - no (3/20)^n cage premise exists in the bundle.      *)
(* Dependencies. Stdlib QArith/ZArith/Arith/Lia/Qpower; piu_mu_criterion    *)
(*            (QleT/QltT/QeqT/ZleT/NleT/and2/and3, epos, MuBound);          *)
(*            LW0LeibWindow (leiblw_Id/leiblw_eq_id, Set equality carrier). *)
(* References. Tau-power linear-form criterion |x - p/q| >=                 *)
(*            c0/q^(1 + sigma/tau), c0 = 1/(2*kappa), mu(x) <= 1+sigma/tau; *)
(*            escape chain 2^(sigma*tau*n) <= kappa^2 * q^(sigma+tau).      *)
(* Constructivity. Every statement Set-carried (QleT/QltT/QeqT/ZleT/NleT,   *)
(*            and2/and3, sigT, leiblw_Id); Prop reasoning only inside       *)
(*            proofs; every export ends in Defined (zero Qed). Residual     *)
(*            Prop occurrences are mirrors of landed forms: (i) Set order   *)
(*            carrier constructor args (x <= y -> ...); (ii) landed         *)
(*            MuBound/Hesc `1 <= q` arrows, verbatim; (iii) the strict nat  *)
(*            limb 2*q < 2^(2*nesc q) restated as piu_mu_NleT (S (2*q))     *)
(*            (2^(2*nesc q)). vm_compute on concrete pins only.             *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""               *)
(*            planb1_hcage_zerotouch_prescription.v (Rocq 9.3, single       *)
(*            lane); tail Print Assumptions audit per lemma.                *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith.
From Stdlib Require Import ZArith Arith.Arith Lia.
From Stdlib Require Import Qpower.
Require Import piu_mu_criterion.
Require Import LW0LeibWindow.

(* ================================================================== *)
(* Section 1. The value pin block: tau = 2 alive, sigma = 18,          *)
(*            span = sigma + tau = 20, rate-slot exponent              *)
(*            E = span/tau = 10 (exact division), slot = 1 + E = 11,   *)
(*            kappa = 12^7 = 35831808 = 2^14 * 3^7, c0 = 1/(2*kappa).  *)
(*            The previous-chain value pins (sigma = 12, span 14,      *)
(*            exact exponent 7, slot 8) are recorded for contrast.     *)
(* ================================================================== *)

Definition planb_b_tau : nat := 2%nat.
Definition planb_b_sigma : nat := 18%nat.
Definition planb_b_kappa : Q := (35831808 # 1)%Q.
Definition planb_b_span : nat := (planb_b_sigma + planb_b_tau)%nat.
Definition planb_b_E : nat := Nat.div (S planb_b_span) 2%nat.
Definition planb_b_slot : nat := S planb_b_E.
Definition planb_b_c0 : Q := (1 # 1) / (2 * planb_b_kappa)%Q.

Lemma planb_b_tau_pin : leiblw_Id planb_b_tau 2%nat.
Proof. apply leiblw_eq_id. reflexivity. Defined.

Lemma planb_b_sigma_pin : leiblw_Id planb_b_sigma 18%nat.
Proof. apply leiblw_eq_id. reflexivity. Defined.

(* the span moves 14 -> 20 (sigma = 18 with tau = 2 alive). *)
Lemma planb_b_span_20 : leiblw_Id planb_b_span 20%nat.
Proof. apply leiblw_eq_id. reflexivity. Defined.

(* the rate-slot exponent E = span/tau = 20/2 = 10, exact division:  *)
(* at the previous odd span 19 the ceiling ceil(19/2) = 10 absorbed  *)
(* a half-integer remainder inside the rate dance; the 7 -> 10       *)
(* replacement stands.                                               *)
Lemma planb_b_E_10 : leiblw_Id planb_b_E 10%nat.
Proof. apply leiblw_eq_id. reflexivity. Defined.

Lemma planb_b_E_is_ceil_span :
  leiblw_Id planb_b_E (Nat.div (planb_b_span + 1) 2%nat).
Proof. apply leiblw_eq_id. reflexivity. Defined.

(* the slot moves 8 -> 11 (1 + E). *)
Lemma planb_b_slot_11 : leiblw_Id planb_b_slot 11%nat.
Proof. apply leiblw_eq_id. reflexivity. Defined.

(* kappa unchanged: 35831808 = 12^7 = 2^14 * 3^7. *)
Lemma planb_b_kappa_pin : piu_mu_QeqT planb_b_kappa (35831808 # 1)%Q.
Proof. apply piu_mu_QeqT_i. reflexivity. Defined.

(* the previous-chain contrast faces: sigma = 12, span 14, exact *)
(* division 7, slot 8.                                           *)
Lemma planb_b_old_sigma : leiblw_Id (12 + 2)%nat 14%nat.
Proof. apply leiblw_eq_id. reflexivity. Defined.

Lemma planb_b_old_exp : leiblw_Id (Nat.div (12 + 2) 2) 7%nat.
Proof. apply leiblw_eq_id. reflexivity. Defined.

Lemma planb_b_old_slot : leiblw_Id (1 + Nat.div (12 + 2) 2)%nat 8%nat.
Proof. apply leiblw_eq_id. reflexivity. Defined.

(* ================================================================== *)
(* Section 2. Calibration anchors (exact). The E3 re-derivation at     *)
(*            sigma = 18 rests on: 2^8 <= 3^14 (the q = 1 base,        *)
(*            36 = 28 + 8), 2^21 <= 3^14 (the corrected-branch excess, *)
(*            49 = 28 + 21), and the lone corrected point q = 3:       *)
(*            2^72 <= 2^28 * 3^14 * 3^20. Z-carried ground faces with  *)
(*            binary-Z numerals; the nat forms are transported via     *)
(*            Nat2Z.inj_le + Nat2Z.inj_pow/inj_mul.                    *)
(* ================================================================== *)

Lemma planb_b_anchor_E3_lo_z : piu_mu_ZleT (2 ^ 8) (3 ^ 14)%Z.
Proof.
  apply piu_mu_ZleT_i.
  replace (2 ^ 8)%Z with 256%Z by reflexivity.
  replace (3 ^ 14)%Z with 4782969%Z by reflexivity.
  lia.
Defined.

Lemma planb_b_anchor_E3_mid_z : piu_mu_ZleT (2 ^ 21) (3 ^ 14)%Z.
Proof.
  apply piu_mu_ZleT_i.
  replace (2 ^ 21)%Z with 2097152%Z by reflexivity.
  replace (3 ^ 14)%Z with 4782969%Z by reflexivity.
  lia.
Defined.

Lemma planb_b_anchor_E3_q3_z : piu_mu_ZleT (2 ^ 72) (2 ^ 28 * 3 ^ 14 * 3 ^ 20)%Z.
Proof.
  apply piu_mu_ZleT_i.
  vm_compute. discriminate.
Defined.

Lemma planb_b_anchor_E3_lo : piu_mu_NleT (2 ^ 8) (3 ^ 14)%nat.
Proof.
  apply piu_mu_NleT_i.
  apply (proj2 (Nat2Z.inj_le (2 ^ 8) (3 ^ 14))).
  rewrite !Nat2Z.inj_pow.
  replace (Z.of_nat 2) with 2%Z by reflexivity.
  replace (Z.of_nat 8) with 8%Z by reflexivity.
  replace (Z.of_nat 3) with 3%Z by reflexivity.
  replace (Z.of_nat 14) with 14%Z by reflexivity.
  destruct planb_b_anchor_E3_lo_z as [Hz].
  exact Hz.
Defined.

Lemma planb_b_anchor_E3_mid : piu_mu_NleT (2 ^ 21) (3 ^ 14)%nat.
Proof.
  apply piu_mu_NleT_i.
  apply (proj2 (Nat2Z.inj_le (2 ^ 21) (3 ^ 14))).
  rewrite !Nat2Z.inj_pow.
  replace (Z.of_nat 2) with 2%Z by reflexivity.
  replace (Z.of_nat 21) with 21%Z by reflexivity.
  replace (Z.of_nat 3) with 3%Z by reflexivity.
  replace (Z.of_nat 14) with 14%Z by reflexivity.
  destruct planb_b_anchor_E3_mid_z as [Hz].
  exact Hz.
Defined.

Lemma planb_b_anchor_E3_q3 : piu_mu_NleT (2 ^ 72) (2 ^ 28 * 3 ^ 14 * 3 ^ 20)%nat.
Proof.
  apply piu_mu_NleT_i.
  apply (proj2 (Nat2Z.inj_le (2 ^ 72) (2 ^ 28 * 3 ^ 14 * 3 ^ 20))).
  rewrite !Nat2Z.inj_mul.
  rewrite !Nat2Z.inj_pow.
  replace (Z.of_nat 2) with 2%Z by reflexivity.
  replace (Z.of_nat 72) with 72%Z by reflexivity.
  replace (Z.of_nat 28) with 28%Z by reflexivity.
  replace (Z.of_nat 14) with 14%Z by reflexivity.
  replace (Z.of_nat 3) with 3%Z by reflexivity.
  replace (Z.of_nat 20) with 20%Z by reflexivity.
  destruct planb_b_anchor_E3_q3_z as [Hz].
  exact Hz.
Defined.

(* ================================================================== *)
(* Section 3. The escape witnesses and the sigma = 18 escape faces:    *)
(*            the E1 limb alive at both witnesses, and the E3 exponent *)
(*            chain re-derived over the lower-edge witness planb_b_nlo.*)
(* ================================================================== *)

(* The stock escape witness: nesc q = 1 + div2 (1 + log2 q). *)
Definition planb_b_nesc (q : nat) : nat :=
  Datatypes.S (Nat.div2 (Datatypes.S (Nat.log2 q))).

Lemma planb_b_nesc_bounds : forall q : nat,
  piu_mu_and2 (piu_mu_NleT (Nat.log2 q + 2) (2 * planb_b_nesc q))
              (piu_mu_NleT (2 * planb_b_nesc q) (Nat.log2 q + 3)).
Proof.
  intros q. unfold planb_b_nesc.
  set (m := Nat.log2 q) in *.
  assert (Hd : (Datatypes.S m
                = 2 * Nat.div2 (Datatypes.S m)
                + Nat.b2n (Nat.odd (Datatypes.S m)))%nat)
    by apply Nat.div2_odd.
  assert (Hb : (Nat.b2n (Nat.odd (Datatypes.S m)) <= 1)%nat).
  { destruct (Nat.odd (Datatypes.S m)); cbn; lia. }
  apply piu_mu_and2_i; apply piu_mu_NleT_i; lia.
Defined.

(* E1 window limb at the stock witness (tau = 2 alive, unchanged by   *)
(* the sigma move): the strict face 2*q < 2^(2*nesc q) restated       *)
(* Set-carried as the successor-le face below.                        *)
Lemma planb_b_esc_E1_nat : forall q : nat,
  piu_mu_NleT 1 q ->
  piu_mu_NleT (Datatypes.S (2 * q)) (2 ^ (2 * planb_b_nesc q))%nat.
Proof.
  intros q Hq1. destruct Hq1 as [Hq].
  assert (Hstrict : (2 * q < 2 ^ (2 * planb_b_nesc q))%nat).
  { destruct (Nat.log2_spec (2 * q)) as [_ Hlt]; [lia |].
    rewrite (Nat.log2_double q) in Hlt by lia.
    apply (Nat.lt_le_trans _ (2 ^ (Datatypes.S (Datatypes.S (Nat.log2 q))))).
    - exact Hlt.
    - apply Nat.pow_le_mono_r; [lia |].
      replace (Datatypes.S (Datatypes.S (Nat.log2 q)))%nat
        with (Nat.log2 q + 2)%nat by lia.
      destruct (planb_b_nesc_bounds q) as [Hlo _].
      destruct Hlo as [Hlop].
      exact Hlop. }
  apply piu_mu_NleT_i. lia.
Defined.

(* Lower-edge window witness: nlo q is the minimal n with             *)
(* 2*q <= 2^(2*n): the div2 half of log2 q + 2, stepped by one        *)
(* exactly when the half falls short of the growth limb (the          *)
(* decidable nat comparison below). The stock witness nesc leaves the *)
(* sigma = 18 window at the lone point q = 2 (whose only admissible   *)
(* witness is 1); nlo 2 = 1 lands inside, and nlo meets both escape   *)
(* limbs on the measured range q <= 2^20.                             *)
Definition planb_b_nlo (q : nat) : nat :=
  let m := Nat.div2 (Nat.log2 q + 2) in
  if Nat.ltb (2 ^ (2 * m)) (2 * q) then S m else m.

(* the repair point: the stock witness candidate 2 sits one above the  *)
(* sigma = 18 window at q = 2; nlo 2 = 1 lands inside.                 *)
Lemma planb_b_nlo_pin_q2 : leiblw_Id (planb_b_nlo 2) 1%nat.
Proof. apply leiblw_eq_id. reflexivity. Defined.

(* Growth limb at the lower-edge witness: 2q <= 2^(2*nlo q). The       *)
(* non-strict face matches the escape-slot growth premise (NleT form); *)
(* the strict stock face planb_b_esc_E1_nat stays for the sigma = 17   *)
(* consumption instance of Section 4.                                  *)
Lemma planb_b_esc_E1_lo_nat : forall q : nat,
  piu_mu_NleT 1 q ->
  piu_mu_NleT (2 * q) (2 ^ (2 * planb_b_nlo q))%nat.
Proof.
  intros q Hq1. destruct Hq1 as [Hq].
  assert (Hface : (2 * q <= 2 ^ (2 * planb_b_nlo q))%nat).
  { destruct (Nat.log2_spec q) as [Hge Hlt]; [lia |].
    assert (Hd : (Nat.log2 q + 2
                  = 2 * Nat.div2 (Nat.log2 q + 2)
                  + Nat.b2n (Nat.odd (Nat.log2 q + 2)))%nat)
      by apply Nat.div2_odd.
    assert (Hb : (Nat.b2n (Nat.odd (Nat.log2 q + 2)) <= 1)%nat).
    { destruct (Nat.odd (Nat.log2 q + 2)); cbn; lia. }
    assert (Hmlb : (Nat.log2 q + 1 <= 2 * Nat.div2 (Nat.log2 q + 2))%nat)
      by lia.
    unfold planb_b_nlo.
    destruct (Nat.ltb (2 ^ (2 * Nat.div2 (Nat.log2 q + 2))) (2 * q))
      eqn:Hc; cbn;
      remember (Nat.div2 (Nat.log2 q + 2)) as m eqn:Hmdef.
    - (* corrected branch: witness S m, with 2m >= l+1 lifting the limb *)
      assert (Hbigger : (2 ^ (Nat.log2 q + 2) <= 2 ^ (2 * S m))%nat).
      { apply Nat.pow_le_mono_r; lia. }
      assert (Hq2 : (2 * q < 2 ^ (Nat.log2 q + 2))%nat).
      { assert (Hlt1 : (q < 2 ^ (Nat.log2 q + 1))%nat).
        { replace (Nat.log2 q + 1)%nat with (S (Nat.log2 q))%nat by lia.
          exact Hlt. }
        replace (Nat.log2 q + 2)%nat with (S (Nat.log2 q + 1))%nat by lia.
        rewrite Nat.pow_succ_r'.
        lia. }
      assert (Hchain : (2 * q < 2 ^ (2 * S m))%nat).
      { apply (Nat.lt_le_trans _ (2 ^ (Nat.log2 q + 2)));
          [exact Hq2 | exact Hbigger]. }
      exact (Nat.lt_le_incl _ _ Hchain).
    - (* uncorrected branch: witness m, the ltb negation is the face *)
      exact (proj1 (Nat.ltb_ge _ _) Hc). }
  apply piu_mu_NleT_i. exact Hface.
Defined.

(* E3_nat re-derivation at sigma = 18: the exponent chain              *)
(* 2^(sigma*tau*n) = 2^(36*n) <= kappa^2 * q^(sigma+tau) =             *)
(* 2^28 * 3^14 * q^20, re-derived over the lower-edge window witness   *)
(* planb_b_nlo. Chain, uniform at q = 1: 36*nlo <= 18*log2 q + 36      *)
(* gives 2^(36*nlo) <= q^18 * 2^36 with 36 = 28 + 8 covered by the     *)
(* anchor 2^8 <= 3^14 (the q = 1 base). In the corrected branch at     *)
(* m = div2 (log2 q + 2) >= 2 the split re-forms: 2^(2m-1) < q puts    *)
(* (2^(2m-1))^20 inside q^20 and 36*(m+1) <= 20*(2m-1) + 49 with       *)
(* 49 = 28 + 21 covered by the anchor 2^21 <= 3^14. The lone corrected *)
(* point with m = 1 is q = 3, carried by the exact anchor              *)
(* 2^72 <= 2^28 * 3^14 * 3^20.                                         *)
Lemma planb_b_esc_E3_nat : forall q : nat,
  piu_mu_NleT 1 q ->
  piu_mu_NleT (2 ^ (36 * planb_b_nlo q)) (2 ^ 28 * 3 ^ 14 * q ^ 20)%nat.
Proof.
  intros q Hq1. destruct Hq1 as [Hq].
  assert (Hface : (2 ^ (36 * planb_b_nlo q) <= 2 ^ 28 * 3 ^ 14 * q ^ 20)%nat).
  { destruct (Nat.eq_dec q 3) as [Hq3 | Hne3].
    - (* q = 3: the lone corrected point at m = 1 - exact anchor *)
      rewrite Hq3.
      replace (planb_b_nlo 3) with 2%nat by reflexivity.
      replace (36 * 2)%nat with 72%nat by lia.
      destruct planb_b_anchor_E3_q3 as [Ha3].
      exact Ha3.
    - (* general chain over the two witness branches *)
      destruct (Nat.log2_spec q) as [Hge Hlt]; [lia |].
      assert (Hd : (Nat.log2 q + 2
                    = 2 * Nat.div2 (Nat.log2 q + 2)
                    + Nat.b2n (Nat.odd (Nat.log2 q + 2)))%nat)
        by apply Nat.div2_odd.
      assert (Hb : (Nat.b2n (Nat.odd (Nat.log2 q + 2)) <= 1)%nat).
      { destruct (Nat.odd (Nat.log2 q + 2)); cbn; lia. }
      assert (Hmub : (2 * Nat.div2 (Nat.log2 q + 2)
                      <= Nat.log2 q + 2)%nat) by lia.
      assert (Hmlb : (Nat.log2 q + 1
                      <= 2 * Nat.div2 (Nat.log2 q + 2))%nat) by lia.
      (* witness form, stated as a premise BEFORE the case split: the    *)
      (* destruct then resolves the if inside Hnl per branch, so each    *)
      (* branch rewrites the witness by Hnl alone - no goal-side cbn     *)
      (* (cbn on the literal-heavy RHS would normalize 2^28 * 3^14 into  *)
      (* unary numerals).                                                *)
      assert (Hnl : planb_b_nlo q
                    = (if Nat.ltb (2 ^ (2 * Nat.div2 (Nat.log2 q + 2)))
                                   (2 * q)
                       then S (Nat.div2 (Nat.log2 q + 2))
                       else Nat.div2 (Nat.log2 q + 2))%nat)
        by reflexivity.
      destruct (Nat.ltb (2 ^ (2 * Nat.div2 (Nat.log2 q + 2))) (2 * q))
        eqn:Hc;
        remember (Nat.div2 (Nat.log2 q + 2)) as m eqn:Hmdef.
      + (* corrected branch: witness S m, and 2^(2m) < 2q *)
        rewrite Hnl.
        apply Nat.ltb_lt in Hc.
        (* q <> 3 rules out the m = 1 corrected point, so log2 q >= 2 *)
        assert (Hl2 : (2 <= Nat.log2 q)%nat).
        { destruct (Nat.le_gt_cases (Nat.log2 q) 1) as [Hl1 | Hl2x]; [|lia].
          exfalso. apply Hne3.
          (* the destruct below abstracts Nat.log2 q in the hypotheses too *)
          destruct (Nat.log2 q) as [|l'] eqn:Hlq.
          - cbn in Hmdef, Hlt.
            rewrite Hmdef in Hc. cbn in Hc. lia.
          - assert (Hl0 : l' = 0%nat) by lia.
            rewrite Hl0 in Hmdef, Hlt. cbn in Hmdef, Hlt.
            rewrite Hmdef in Hc. cbn in Hc. lia. }
        assert (Hmge : (2 <= m)%nat) by lia.
        assert (Hqgt : (2 ^ (2 * m - 1) < q)%nat).
        { assert (Hpow : (2 ^ (2 * m) = 2 * 2 ^ (2 * m - 1))%nat).
          { rewrite <- (Nat.pow_succ_r' 2 (2 * m - 1)).
            f_equal. lia. }
          lia. }
        assert (Hkq : (2 ^ (2 * m - 1) <= q)%nat) by lia.
        assert (Hexp1 : (36 * S m <= 20 * (2 * m - 1) + 49)%nat) by lia.
        apply (Nat.le_trans _ (2 ^ (20 * (2 * m - 1) + 49))).
        { apply Nat.pow_le_mono_r; lia. }
        rewrite Nat.pow_add_r.
        replace (20 * (2 * m - 1))%nat with ((2 * m - 1) * 20)%nat by lia.
        rewrite Nat.pow_mul_r.
        assert (Hk20 : ((2 ^ (2 * m - 1)) ^ 20 <= q ^ 20)%nat).
        { apply Nat.pow_le_mono_l. exact Hkq. }
        apply (Nat.le_trans _ (q ^ 20 * 2 ^ 49)).
        { apply Nat.mul_le_mono; [exact Hk20 | apply Nat.le_refl]. }
        assert (Hmid : (2 ^ 49 <= 2 ^ 28 * 3 ^ 14)%nat).
        { replace 49%nat with (28 + 21)%nat by lia.
          rewrite Nat.pow_add_r.
          apply Nat.mul_le_mono; [apply Nat.le_refl |].
          destruct planb_b_anchor_E3_mid as [Ham].
          exact Ham. }
        apply (Nat.le_trans _ (q ^ 20 * (2 ^ 28 * 3 ^ 14))).
        { apply Nat.mul_le_mono; [apply Nat.le_refl | exact Hmid]. }
        rewrite (Nat.mul_comm (q ^ 20) (2 ^ 28 * 3 ^ 14)).
        apply Nat.le_refl.
      + (* uncorrected branch: witness m = div2 (log2 q + 2) *)
        rewrite Hnl.
        assert (Hexp2 : (36 * m <= 18 * Nat.log2 q + 36)%nat) by lia.
        apply (Nat.le_trans _ (2 ^ (18 * Nat.log2 q + 36))).
        { apply Nat.pow_le_mono_r; lia. }
        rewrite Nat.pow_add_r.
        replace (18 * Nat.log2 q)%nat with (Nat.log2 q * 18)%nat by lia.
        rewrite Nat.pow_mul_r.
        assert (Hq18 : ((2 ^ Nat.log2 q) ^ 18 <= q ^ 18)%nat).
        { apply Nat.pow_le_mono_l. exact Hge. }
        apply (Nat.le_trans _ (q ^ 18 * 2 ^ 36)).
        { apply Nat.mul_le_mono; [exact Hq18 | apply Nat.le_refl]. }
        assert (Hlo36 : (2 ^ 36 <= 2 ^ 28 * 3 ^ 14)%nat).
        { replace 36%nat with (28 + 8)%nat by lia.
          rewrite Nat.pow_add_r.
          apply Nat.mul_le_mono; [apply Nat.le_refl |].
          destruct planb_b_anchor_E3_lo as [Hal].
          exact Hal. }
        apply (Nat.le_trans _ (q ^ 18 * (2 ^ 28 * 3 ^ 14))).
        { apply Nat.mul_le_mono; [apply Nat.le_refl | exact Hlo36]. }
        rewrite (Nat.mul_comm (q ^ 18) (2 ^ 28 * 3 ^ 14)).
        apply Nat.mul_le_mono; [apply Nat.le_refl |].
        apply Nat.pow_le_mono_r; lia. }
  apply piu_mu_NleT_i. exact Hface.
Defined.

(* ================================================================== *)
(* Section 4. The consumption face: the five premises explicit, the    *)
(*            (3/20)^n cage premise absent.                            *)
(* ================================================================== *)

(* The value slot: Hval supplied DIRECTLY as an explicit premise -     *)
(* no (3/20)^n cage premise exists anywhere in the bundle; this is     *)
(* the whole of the cage-free semantics of the consumption face.       *)
Definition planb_b_hval_direct (A B : nat -> Z) (dval : Z -> Z -> Q) : Set :=
  forall n : nat,
    piu_mu_QleT (dval (A n) (B n) * piu_mu_epos (2 * n)) (1 # 1)%Q.

(* The coefficient-growth slot at sigma = 17. *)
Definition planb_b_hcoef17 (A B : nat -> Z) : Set :=
  forall n : nat,
    piu_mu_and2
      (piu_mu_ZleT (Z.abs (A n)) (2 ^ Z.of_nat (17 * n))%Z)
      (piu_mu_ZleT (Z.abs (B n)) (2 ^ Z.of_nat (17 * n))%Z).

(* The escape slot at (sigma, tau) = (17, 2): an escape index n with   *)
(* 2q <= 2^(2n), the nonvanishing limb |A(n)*q + B(n)*p| >= 1, and the *)
(* exponent face 2^(34n) <= kappa^2 * q^19.                            *)
Definition planb_b_hesc17 (A B : nat -> Z) (dval : Z -> Z -> Q) : Set :=
  forall (p : Z) (q : nat), piu_mu_NleT 1 q ->
    sigT (fun n : nat => piu_mu_and3
      (piu_mu_QleT (inject_Z (Z.of_nat (2 * q))) (piu_mu_epos (2 * n)))
      (piu_mu_ZleT 1 (Z.abs (A n * Z.of_nat q + B n * p)))
      (piu_mu_QleT (Qpower (piu_mu_epos (17 * n)) (Z.of_nat 2))
        (Qpower (35831808 # 1)%Q (Z.of_nat 2)
         * Qpower (inject_Z (Z.of_nat q)) (Z.of_nat (17 + 2)))%Q)).

(* THE CONSUMPTION FACE: the five-premise criterion closes to MuBound  *)
(* at the pins with Hp/Hcoef17/Hval-direct/Htri/Hesc17 all explicit.   *)
(* The cage premise is bypassed wholesale - the conclusion is the same *)
(* MuBound shape a cage-mediated chain reaches, here reached without   *)
(* it.                                                                 *)
Theorem planb_b_mubound_zerotouch :
  forall (A B : nat -> Z) (dval : Z -> Z -> Q),
  (forall a b : Z, piu_mu_QleT 0 (dval a b)) ->
  planb_b_hcoef17 A B ->
  planb_b_hval_direct A B dval ->
  (forall (a b p : Z) (q : nat), piu_mu_NleT 1 q ->
    piu_mu_QleT (inject_Z (Z.abs (a * Z.of_nat q + b * p)))
      ((inject_Z (Z.of_nat q) * dval a b
        + inject_Z (Z.abs b) * dval (Z.of_nat q) (- p)%Z)%Q)) ->
  planb_b_hesc17 A B dval ->
  piu_mu_MuBound 17%nat 2%nat dval (35831808 # 1)%Q (1 # 2)%Q.
Proof.
  intros A B dval Hp Hc Hv Ht He.
  apply (piu_mu_criterion 17%nat 2%nat dval A B (35831808 # 1)%Q).
  - apply piu_mu_NleT_i. lia.
  - apply piu_mu_QltT_i. unfold Qlt. cbn. lia.
  - exact Hp.
  - exact Hc.
  - exact Hv.
  - intros a b p q Hq. apply (Ht a b p q). apply piu_mu_NleT_i. exact Hq.
  - intros p q Hq. apply (He p q). apply piu_mu_NleT_i. exact Hq.
Defined.

(* ================================================================== *)
(* Section 5. Assumption audit: one Print Assumptions per lemma.       *)
(* ================================================================== *)

Print Assumptions planb_b_tau_pin.
Print Assumptions planb_b_sigma_pin.
Print Assumptions planb_b_span_20.
Print Assumptions planb_b_E_10.
Print Assumptions planb_b_E_is_ceil_span.
Print Assumptions planb_b_slot_11.
Print Assumptions planb_b_kappa_pin.
Print Assumptions planb_b_old_sigma.
Print Assumptions planb_b_old_exp.
Print Assumptions planb_b_old_slot.
Print Assumptions planb_b_anchor_E3_lo_z.
Print Assumptions planb_b_anchor_E3_mid_z.
Print Assumptions planb_b_anchor_E3_q3_z.
Print Assumptions planb_b_anchor_E3_lo.
Print Assumptions planb_b_anchor_E3_mid.
Print Assumptions planb_b_anchor_E3_q3.
Print Assumptions planb_b_nesc_bounds.
Print Assumptions planb_b_esc_E1_nat.
Print Assumptions planb_b_nlo_pin_q2.
Print Assumptions planb_b_esc_E1_lo_nat.
Print Assumptions planb_b_esc_E3_nat.
Print Assumptions planb_b_mubound_zerotouch.
