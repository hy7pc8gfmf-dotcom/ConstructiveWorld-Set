(* ===================================================================== *)
(* File        : cwb_wall_hwin_track.v                                   *)
(* Mission. independent march soundness leaf for the Hwin window [601,   *)
(*   500000] of the Rosser-Schoenfeld psi ladder. Composes the certified *)
(*   hint-block decisions cwb_dec_00 and cwb_dec_19, the accumulator     *)
(*   induction cwb_checkHintBlock_acc, the guard induction               *)
(*   cwb_checkHintBlock_guard, and the length pins cwb_len_00 and        *)
(*   cwb_len_19 with the certified prefix bracket psi_prefix_600 at 600. *)
(*   Exports both the unconditional march track composition              *)
(*   hwin_track_sound and the parametric hint-block soundness and window *)
(*   closure hwin_window_of_pin over any per-prime pin on [2, 500001].   *)
(* Statements. hwin_guard_to_slope, hwin_hintUnits_nonneg,               *)
(*   hwin_track_len_00, hwin_track_len_19, hwin_track_acc_00,            *)
(*   hwin_track_acc_19, hwin_track_acc_chain, hwin_track_guard_half1,    *)
(*   hwin_track_guard_half2, hwin_track_sound,                           *)
(*   hwin_hint_majorant_of_pin, hwin_hintBlock_sound_prefix,             *)
(*   hwin_track_psi_endpoints_of_pin, hwin_half1_of_pin,                 *)
(*   hwin_half2_of_pin, hwin_window_of_pin.                              *)
(* Dependencies. cwb_rs_induct, cwb_rs_induct_leaf_prefix,               *)
(*   cwb_rs_induct_leaf_struct, cwb_rs_induct_leaf_certs; stdlib List,   *)
(*   PeanoNat, Lia, QArith.QArith, ZArith, Lqa.                          *)
(* References. cwb_rs_induct_close.v; cwb_rs_induct_leaf_prefix.v:22;    *)
(*   cwb_rs_induct_leaf_struct.v:46,130;                                 *)
(*   cwb_rs_induct_leaf_certs.v:84,109 (decisions, guards, length pins). *)
(* Constructivity. all statements Set-carried; kernel-closed (Print      *)
(*   Assumptions clean); no real-number library and no classical         *)
(*   imports; transparent Defined.                                       *)
(* Build. coqc.exe -native-compiler no -bytecode-compiler yes -q -Q      *)
(*   <sandbox>/work/kit/kit "" cwb_wall_hwin_track.v                     *)
(* ===================================================================== *)

From Stdlib Require Import List PeanoNat Lia.
From Stdlib Require Import QArith.QArith ZArith.
From Stdlib Require Import Lqa.
Require Import cwb_rs_induct_close.
Require Import cwb_rs_induct_leaf_prefix.
Require Import cwb_rs_induct_leaf_struct.
Require Import cwb_rs_induct_leaf_certs.
Import ListNotations.
Open Scope Q_scope.

(* ==================== Section 1. Integer-to-rational passages ==================== *)

(* Convert the certified integer slope guard 693148 * acc <= 8310632 * m
   into the rational slope bound acc * (693148 / 8000000) <= rsis_slope * m,
   using the exact identity 8 * 1038829 = 8310632. *)
Lemma hwin_guard_to_slope : forall (acc : Z) (m : nat),
  zzZLeT (693148 * acc) (8310632 * Z.of_nat m) ->
  rsiQleT (rsi_QofZ acc * rsi_cQ) (rsis_slope * rsi_QofN m)%Q.
Proof.
  intros acc m Hg.
  unfold zzZLeT in Hg.
  apply rsi_id_eq_true in Hg.
  apply Z.leb_le in Hg.
  apply rsi_le_imp_qleT.
  unfold rsi_QofZ, rsi_cQ, rsis_slope, rsi_QofN, Qle, Qmult.
  cbn [Qnum Qden Pos.mul].
  lia.
Defined.

(* Every witness hint code contributes a nonnegative unit weight. *)
Lemma hwin_hintUnits_nonneg : forall c : Z,
  zzZLeT 0 (cwb_hintUnits c).
Proof.
  intro c. unfold zzZLeT, cwb_hintUnits.
  destruct (Z.eqb (cwb_codeExp c) 0) eqn:E.
  - apply rsi_zLeT_of. reflexivity.
  - unfold rsi_logUnitsZ.
    pose proof (Z.log2_nonneg (Z.pow (cwb_codeBase c) 8%Z)) as Hln.
    rewrite (proj2 (Z.leb_le 0%Z (Z.log2 (Z.pow (cwb_codeBase c) 8%Z) + 1)%Z) ltac:(lia)).
    apply rsiId_refl.
Defined.

(* ==================== Section 2. Certified march length, accumulator, and guard pins ==================== *)

(* Set-carried length pin for block 00: 600 + length cwb_hints_00 = 25600. *)
Theorem hwin_track_len_00 : zzNatEqT (600 + length cwb_hints_00) 25600.
Proof.
  unfold zzNatEqT.
  rewrite cwb_len_00.
  rewrite Nat.eqb_refl.
  apply rsiId_refl.
Defined.

(* Set-carried length pin for block 19: 25600 + length cwb_hints_19 = 500000. *)
Theorem hwin_track_len_19 : zzNatEqT (25600 + length cwb_hints_19) 500000.
Proof.
  unfold zzNatEqT.
  rewrite cwb_len_19.
  rewrite Nat.eqb_refl.
  apply rsiId_refl.
Defined.

(* Block 00 accumulator pin: from 6919 at 600, walking cwb_hints_00 reaches 296583. *)
Theorem hwin_track_acc_00 :
  zzZEqT (6919 + cwb_sumHints cwb_hints_00)%Z 296583.
Proof.
  exact (cwb_checkHintBlock_acc cwb_hints_00 600 (Z.of_nat 600)
           6919 296583 600 cwb_dec_00).
Defined.

(* Block 19 accumulator pin: from 296583 at 25600, walking cwb_hints_19 reaches 5793100. *)
Theorem hwin_track_acc_19 :
  zzZEqT (296583 + cwb_sumHints cwb_hints_19)%Z 5793100.
Proof.
  exact (cwb_checkHintBlock_acc cwb_hints_19 25600 (Z.of_nat 25600)
           296583 5793100 600 cwb_dec_19).
Defined.

(* Chained accumulator pin from 600 through 25600 to 500000. *)
Theorem hwin_track_acc_chain :
  zzZEqT (6919 + cwb_sumHints cwb_hints_00 + cwb_sumHints cwb_hints_19)%Z 5793100.
Proof.
  pose proof (rsi_zEqT_eq _ _ hwin_track_acc_00) as H00.
  pose proof (rsi_zEqT_eq _ _ hwin_track_acc_19) as H19.
  apply rsi_zEqT_of.
  rewrite H00.
  exact H19.
Defined.

(* Per-point rational slope guard on the first half-window [601, 25600]. *)
Theorem hwin_track_guard_half1 :
  forall m : nat, zzNatLeT 601 m -> zzNatLeT m 25600 ->
    rsiQleT (rsi_QofZ (6919 + cwb_sumHints (firstn (m - 600) cwb_hints_00)) * rsi_cQ)
            (rsis_slope * rsi_QofN m)%Q.
Proof.
  intros m Hlo Hhi.
  pose proof (rsis_zzNatLeT_imp_le 601 m Hlo) as Hlo'.
  pose proof (rsis_zzNatLeT_imp_le m 25600 Hhi) as Hhi'.
  apply hwin_guard_to_slope.
  apply (cwb_checkHintBlock_guard cwb_hints_00 600 600 (Z.of_nat 600)
           6919 296583 m cwb_dec_00).
  - reflexivity.
  - lia.
  - rewrite cwb_len_00. exact Hhi'.
  - lia.
Defined.

(* Per-point rational slope guard on the second half-window [25601, 500000]. *)
Theorem hwin_track_guard_half2 :
  forall m : nat, zzNatLeT 25601 m -> zzNatLeT m 500000 ->
    rsiQleT (rsi_QofZ (296583 + cwb_sumHints (firstn (m - 25600) cwb_hints_19)) * rsi_cQ)
            (rsis_slope * rsi_QofN m)%Q.
Proof.
  intros m Hlo Hhi.
  pose proof (rsis_zzNatLeT_imp_le 25601 m Hlo) as Hlo'.
  pose proof (rsis_zzNatLeT_imp_le m 500000 Hhi) as Hhi'.
  assert (H25600_lt : (25600 < 25601)%nat) by (apply Nat.ltb_lt; vm_compute; reflexivity).
  assert (H600_le : (600 <= 25601)%nat) by (apply Nat.leb_le; vm_compute; reflexivity).
  apply hwin_guard_to_slope.
  apply (cwb_checkHintBlock_guard cwb_hints_19 25600 600 (Z.of_nat 25600)
           296583 5793100 m cwb_dec_19).
  - reflexivity.
  - lia.
  - rewrite cwb_len_19. exact Hhi'.
  - lia.
Defined.

(* March soundness composition: combines the certified prefix bracket
   psi_prefix_600 at 600 with the block 00 and block 19 length pins,
   accumulator targets (296583 at 25600 and 5793100 at 500000), and
   per-point rational slope guards across both half-windows. *)
Theorem hwin_track_sound :
  prod (rsiQleT (rsi_psi_ub 600) (rsi_QofZ 6919 * rsi_cQ))
    (prod (zzNatEqT (600 + length cwb_hints_00) 25600)
      (prod (zzZEqT (6919 + cwb_sumHints cwb_hints_00)%Z 296583)
        (prod (zzNatEqT (25600 + length cwb_hints_19) 500000)
          (prod (zzZEqT (296583 + cwb_sumHints cwb_hints_19)%Z 5793100)
            (prod (zzZEqT (6919 + cwb_sumHints cwb_hints_00
                           + cwb_sumHints cwb_hints_19)%Z 5793100)
              (prod (forall m : nat, zzNatLeT 601 m -> zzNatLeT m 25600 ->
                       rsiQleT
                         (rsi_QofZ (6919 + cwb_sumHints (firstn (m - 600) cwb_hints_00))
                          * rsi_cQ)
                         (rsis_slope * rsi_QofN m)%Q)
                    (forall m : nat, zzNatLeT 25601 m -> zzNatLeT m 500000 ->
                       rsiQleT
                         (rsi_QofZ (296583 + cwb_sumHints (firstn (m - 25600) cwb_hints_19))
                          * rsi_cQ)
                         (rsis_slope * rsi_QofN m)%Q))))))).
Proof.
  split.
  - exact cwb_rs_induct_leaf_prefix.psi_prefix_600.
  - split.
    + exact hwin_track_len_00.
    + split.
      * exact hwin_track_acc_00.
      * split.
        -- exact hwin_track_len_19.
        -- split.
           ++ exact hwin_track_acc_19.
           ++ split.
              ** exact hwin_track_acc_chain.
              ** split.
                 --- exact hwin_track_guard_half1.
                 --- exact hwin_track_guard_half2.
Defined.

(* ==================== Section 3. Per-step hint majorant and block soundness ==================== *)

(* Given any per-prime pin over [2, 500001], every accepted witness
   factor check bounds the certified weight carrier rsi_lambda_ub m by
   the scaled hint unit weight cwb_hintUnits c * rsi_cQ. *)
Theorem hwin_hint_majorant_of_pin :
  (forall p : Z, zzZLeT 2 p -> zzZLeT p 500001 ->
     rsiQleT (rsi_prime_lnub p) (rsi_QofZ (rsi_logUnitsZ p) * rsi_cQ)) ->
  forall (m : nat) (c : Z),
    zzNatLeT m 500000 ->
    zzBoolT (cwb_checkFactorZ (Z.of_nat m) (cwb_codeBase c) (cwb_codeExp c)) ->
    rsiQleT (rsi_lambda_ub m) (rsi_QofZ (cwb_hintUnits c) * rsi_cQ).
Proof.
  intros Hpin m c Hm_le Hchk.
  pose proof (rsis_zzNatLeT_imp_le m 500000 Hm_le) as Hm.
  assert (H500k : (Z.of_nat 500000 = 500000)%Z) by (vm_compute; reflexivity).
  assert (HmZ : (Z.of_nat m <= 500000)%Z).
  { rewrite <- H500k. apply Nat2Z.inj_le. exact Hm. }
  pose proof (rsi_boolT_true _ Hchk) as Hfac.
  unfold rsi_lambda_ub.
  destruct (rsi_baseZ m) as [p|] eqn:Ebase.
  - apply rsi_le_imp_qleT.
    (* Prime-power case: extract primality, bound p <= 500001, and Z.of_nat m = p ^ S j. *)
    assert (Hpow_gen : forall (fuel : nat) (q n acc : Z),
      (1 <= q)%Z -> (1 <= acc)%Z ->
      rsi_powmatchZ fuel q n acc = true ->
      exists i : nat, (n = acc * q ^ Z.of_nat i)%Z).
    { induction fuel as [|f IH]; intros q n acc Hq Hacc Hpm.
      - discriminate.
      - cbn [rsi_powmatchZ] in Hpm.
        destruct (Z.compare acc n) eqn:Ecmp.
        + exists 0%nat. cbn [Z.of_nat]. rewrite Z.pow_0_r, Z.mul_1_r.
          symmetry. apply Z.compare_eq. exact Ecmp.
        + assert (Haccq : (1 <= acc * q)%Z) by nia.
          destruct (IH q n (acc * q)%Z Hq Haccq Hpm) as [i Hi].
          exists (S i)%nat.
          rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
          rewrite Hi. ring.
        + discriminate. }
    assert (Hbase_info :
      rsi_is_primeZ p = true /\ (2 <= p <= 500001)%Z /\
      exists j : nat, (Z.of_nat m = p ^ Z.of_nat (S j))%Z).
    { unfold rsi_baseZ in Ebase.
      destruct (rsi_is_primeZ (Z.of_nat m)) eqn:Em.
      - injection Ebase as Hp. subst p.
        assert (H2 : (2 <= Z.of_nat m)%Z).
        { unfold rsi_is_primeZ in Em. apply andb_true_iff in Em.
          apply Z.leb_le. exact (proj1 Em). }
        repeat split; try exact Em; try lia.
        exists 0%nat. cbn [Z.of_nat]. rewrite Z.pow_1_r. reflexivity.
      - apply find_some in Ebase. destruct Ebase as [Hin Hpred].
        apply andb_true_iff in Hpred. destruct Hpred as [Hpm Hpr].
        pose proof (rsi_seqZ_in (Nat.div2 m) 2 p Hin) as [Hlo Hhi].
        assert (Hd : (Nat.div2 m <= m)%nat).
        { destruct m as [|q]; [cbn; lia | pose proof (Nat.le_div2 q); lia]. }
        assert (HdmZ : (Z.of_nat (Nat.div2 m) <= 500000)%Z).
        { pose proof (proj1 (Nat2Z.inj_le _ _) Hd). lia. }
        destruct (Hpow_gen (S m) p (Z.of_nat m) p ltac:(lia) ltac:(lia) Hpm) as [j Hj].
        repeat split; try exact Hpr; try lia.
        exists j.
        rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
        rewrite Hj. ring. }
    destruct Hbase_info as [Hpr [[Hp2 Hpmax] [j Hmj]]].
    (* Prime divisor scan from rsi_is_primeZ p = true. *)
    assert (Hscan : forall d : Z, (2 <= d < p)%Z -> (p mod d <> 0)%Z).
    { intros d Hd.
      unfold rsi_is_primeZ in Hpr. apply andb_true_iff in Hpr.
      destruct Hpr as [_ Hall].
      assert (Hin : In d (rsi_seqZ (Z.to_nat (p - 2)) 2)).
      { apply rsi_seqZ_all.
        replace (Z.of_nat (Z.to_nat (p - 2))) with (p - 2)%Z
          by (symmetry; apply Z2Nat.id; lia).
        lia. }
      pose proof (proj1 (forallb_forall
        (fun x : Z => negb (Z.eqb (Z.modulo p x) 0))
        (rsi_seqZ (Z.to_nat (p - 2)) 2)) Hall d Hin) as Hf.
      apply negb_true_iff in Hf.
      intro Hmod. rewrite Hmod in Hf. discriminate Hf. }
    (* Euclid's lemma via Z.gauss. *)
    assert (Hgauss : forall x y : Z, (p | x * y)%Z -> (p | x)%Z \/ (p | y)%Z).
    { intros x y Hxy.
      destruct (Z.eq_dec (x mod p) 0%Z) as [Hdiv | Hndiv].
      - left. apply (proj1 (Z.mod_divide x p ltac:(lia))). exact Hdiv.
      - right.
        assert (Hgcd1 : Z.gcd p x = 1%Z).
        { set (g := Z.gcd p x).
          assert (Hg0 : (0 <= g)%Z) by (unfold g; apply Z.gcd_nonneg).
          assert (Hgp : (g | p)%Z) by (unfold g; apply Z.gcd_divide_l).
          assert (Hgx : (g | x)%Z) by (unfold g; apply Z.gcd_divide_r).
          assert (Hgnz : (g <> 0)%Z).
          { intro Hz. rewrite Hz in Hgp. destruct Hgp as [q Hq]. lia. }
          assert (Hgle : (g <= p)%Z) by (apply Z.divide_pos_le; [lia | exact Hgp]).
          destruct (Z.eq_dec g 1%Z) as [Eg1 | Ng1]; [exact Eg1 |].
          exfalso.
          destruct (Z.eq_dec g p) as [Egp | Ngp].
          - rewrite Egp in Hgx. apply Hndiv.
            apply (proj2 (Z.mod_divide x p ltac:(lia))). exact Hgx.
          - apply (Hscan g ltac:(lia)).
            apply (proj2 (Z.mod_divide p g ltac:(lia))). exact Hgp. }
        exact (Z.gauss p x y Hxy Hgcd1). }
    (* Any prime dividing a natural power divides its base. *)
    assert (Heuclid_pow : forall (b : Z) (e : nat),
      (p | b ^ Z.of_nat e)%Z -> (p | b)%Z).
    { intros b e. induction e as [|e IHe]; intros Hpe.
      - cbn [Z.of_nat] in Hpe. rewrite Z.pow_0_r in Hpe.
        apply Z.divide_1_r in Hpe. destruct Hpe; lia.
      - rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hpe by lia.
        destruct (Hgauss b (b ^ Z.of_nat e)%Z Hpe) as [Hb | Hr];
          [exact Hb | exact (IHe Hr)]. }
    (* Any divisor > 1 of p ^ e is divisible by p. *)
    assert (Hdiv_ppow : forall (e : nat) (d : Z),
      (1 < d)%Z -> (d | p ^ Z.of_nat e)%Z -> (p | d)%Z).
    { induction e as [|e IHe]; intros d Hd Hdp.
      - cbn [Z.of_nat] in Hdp. rewrite Z.pow_0_r in Hdp.
        apply Z.divide_1_r in Hdp. destruct Hdp; lia.
      - rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hdp by lia.
        destruct Hdp as [q Hq].
        assert (Hpdq : (p | d * q)%Z).
        { exists (p ^ Z.of_nat e)%Z. rewrite (Z.mul_comm d q), <- Hq. ring. }
        destruct (Hgauss d q Hpdq) as [Hpd | Hpq].
        + exact Hpd.
        + destruct Hpq as [q' Hq'].
          apply IHe; [exact Hd |].
          exists q'.
          assert (Hmul : (p * (p ^ Z.of_nat e) = p * (q' * d))%Z).
          { rewrite Hq, Hq'. ring. }
          apply Z.mul_reg_l in Hmul; [exact Hmul | lia]. }
    (* Now inspect cwb_checkFactorZ. *)
    set (a := cwb_codeBase c).
    set (k := cwb_codeExp c).
    unfold cwb_checkFactorZ in Hfac.
    fold a k in Hfac.
    destruct (Z.eqb k 0) eqn:Ek.
    + (* Composite witness branch contradicts Z.of_nat m = p ^ S j. *)
      exfalso.
      apply andb_true_iff in Hfac. destruct Hfac as [H1a Hfac1].
      apply andb_true_iff in Hfac1. destruct Hfac1 as [Ham Hfac2].
      apply andb_true_iff in Hfac2. destruct Hfac2 as [Hmod Hgcd].
      apply Z.ltb_lt in H1a.
      apply Z.ltb_lt in Ham.
      apply Z.eqb_eq in Hmod.
      apply Z.eqb_eq in Hgcd.
      set (b := (Z.of_nat m / a)%Z).
      assert (Hdm : (Z.of_nat m = a * b)%Z).
      { pose proof (Z.div_mod (Z.of_nat m) a ltac:(lia)) as Hdivm.
        unfold b. lia. }
      assert (Hb1 : (1 < b)%Z) by nia.
      assert (Hda : (a | p ^ Z.of_nat (S j))%Z) by (exists b; rewrite <- Hmj, Hdm; ring).
      assert (Hdb : (b | p ^ Z.of_nat (S j))%Z) by (exists a; rewrite <- Hmj, Hdm; ring).
      pose proof (Hdiv_ppow (S j) a H1a Hda) as Hpa.
      pose proof (Hdiv_ppow (S j) b Hb1 Hdb) as Hpb.
      pose proof (Z.gcd_greatest a b p Hpa Hpb) as Hpg.
      unfold b in Hpg. rewrite Hgcd in Hpg.
      apply Z.divide_1_r in Hpg. destruct Hpg; lia.
    + (* Prime-power witness branch: a > 0, a ^ k = p ^ S j => p <= a. *)
      apply andb_true_iff in Hfac. destruct Hfac as [Ha0 Hak].
      apply Z.ltb_lt in Ha0.
      apply Z.eqb_eq in Hak.
      assert (Hk_pos : (1 <= k)%Z).
      { unfold k, cwb_codeExp in *.
        pose proof (Z.mod_pos_bound c 32 ltac:(lia)) as Hmb.
        apply Z.eqb_neq in Ek. lia. }
      assert (Hp_div_ak : (p | a ^ Z.of_nat (Z.to_nat k))%Z).
      { rewrite Z2Nat.id by lia.
        rewrite Hak, Hmj, Nat2Z.inj_succ, Z.pow_succ_r by lia.
        exists (p ^ Z.of_nat j)%Z. ring. }
      pose proof (Heuclid_pow a (Z.to_nat k) Hp_div_ak) as Hpa.
      assert (Hp_le_a : (p <= a)%Z) by (apply Z.divide_pos_le; [lia | exact Hpa]).
      assert (Hpow8 : (Z.pow p 8%Z <= Z.pow a 8%Z)%Z).
      { apply Z.pow_le_mono_l. lia. }
      assert (Hunits : (rsi_logUnitsZ p <= rsi_logUnitsZ a)%Z).
      { unfold rsi_logUnitsZ.
        pose proof (Z.log2_le_mono _ _ Hpow8) as Hl2. lia. }
      assert (Hpin_p : rsiQleT (rsi_prime_lnub p) (rsi_QofZ (rsi_logUnitsZ p) * rsi_cQ)).
      { apply (Hpin p).
        - unfold zzZLeT. rewrite (proj2 (Z.leb_le 2%Z p) Hp2). apply rsiId_refl.
        - unfold zzZLeT. rewrite (proj2 (Z.leb_le p 500001%Z) Hpmax). apply rsiId_refl. }
      pose proof (rsi_qleT_imp_le _ _ Hpin_p) as Hpin_q.
      unfold cwb_hintUnits. fold a k. rewrite Ek.
      assert (HcQ_pos : (0 <= rsi_cQ)%Q) by (unfold rsi_cQ, Qle; cbn; lia).
      assert (Hu_q : (rsi_QofZ (rsi_logUnitsZ p) <= rsi_QofZ (rsi_logUnitsZ a))%Q).
      { unfold rsi_QofZ, Qle. cbn [Qnum Qden]. lia. }
      assert (Hmul_q : (rsi_QofZ (rsi_logUnitsZ p) * rsi_cQ
                        <= rsi_QofZ (rsi_logUnitsZ a) * rsi_cQ)%Q).
      { apply (Qmult_le_compat_r _ _ rsi_cQ Hu_q HcQ_pos). }
      lra.
  - (* Non-prime-power case: rsi_lambda_ub m = 0 <= cwb_hintUnits c * rsi_cQ. *)
    apply rsi_le_imp_qleT.
    pose proof (hwin_hintUnits_nonneg c) as Hnn.
    unfold zzZLeT in Hnn.
    apply rsi_id_eq_true in Hnn.
    apply Z.leb_le in Hnn.
    assert (HcQ_pos : (0 <= rsi_cQ)%Q) by (unfold rsi_cQ, Qle; cbn; lia).
    apply Qmult_le_0_compat; [apply rsi_QofZ_pos; exact Hnn | exact HcQ_pos].
Defined.

(* Generic hint-block soundness induction (the hint-march counterpart of
   rsi_checkPsiBlock_sound_prefix): propagates the rational prefix
   bracket from start across every step of cs to start + length cs. *)
Theorem hwin_hintBlock_sound_prefix :
  forall (cs : list Z) (start win : nat) (nz acc target : Z),
    zzZEqT (Z.of_nat start) nz ->
    zzBoolT (cwb_checkHintBlock start nz cs acc target win) ->
    (forall (m : nat) (c : Z),
       zzNatLeT (S start) m -> zzNatLeT m (start + length cs) ->
       zzBoolT (cwb_checkFactorZ (Z.of_nat m) (cwb_codeBase c) (cwb_codeExp c)) ->
       rsiQleT (rsi_lambda_ub m) (rsi_QofZ (cwb_hintUnits c) * rsi_cQ)) ->
    rsiQleT (rsi_psi_ub start) (rsi_QofZ acc * rsi_cQ) ->
    prod (rsiQleT (rsi_psi_ub (start + length cs)) (rsi_QofZ target * rsi_cQ))
         (forall m : nat, zzNatLeT (S start) m -> zzNatLeT m (start + length cs) ->
            rsiQleT (rsi_psi_ub m)
                    (rsi_QofZ (acc + cwb_sumHints (firstn (m - start) cs)) * rsi_cQ)).
Proof.
  intro cs. induction cs as [| c cs' IH];
    intros start win nz acc target Hnz Hchk Hmaj Hstart.
  - pose proof (rsi_boolT_true _ Hchk) as Hb.
    cbn [cwb_checkHintBlock] in Hb.
    apply Z.eqb_eq in Hb.
    split.
    + cbn [length]. rewrite Nat.add_0_r, <- Hb. exact Hstart.
    + intros m Hlo Hhi.
      pose proof (rsis_zzNatLeT_imp_le _ _ Hlo) as Hlo'.
      pose proof (rsis_zzNatLeT_imp_le _ _ Hhi) as Hhi'.
      cbn [length] in Hhi'. exfalso. lia.
  - pose proof (rsi_boolT_true _ Hchk) as Hb.
    cbn [cwb_checkHintBlock] in Hb.
    apply andb_true_iff in Hb. destruct Hb as [Hfac Hrest].
    apply andb_true_iff in Hrest. destruct Hrest as [_ Htail].
    pose proof (rsi_zEqT_eq _ _ Hnz) as HnzE.
    assert (HnzS : (Z.of_nat (S start) = nz + 1)%Z).
    { rewrite Nat2Z.inj_succ, HnzE. lia. }
    assert (HfacS : zzBoolT (cwb_checkFactorZ (Z.of_nat (S start))
                               (cwb_codeBase c) (cwb_codeExp c))).
    { rewrite HnzS. exact (rsi_boolT_of _ Hfac). }
    assert (Hlam : rsiQleT (rsi_lambda_ub (S start))
                           (rsi_QofZ (cwb_hintUnits c) * rsi_cQ)).
    { apply (Hmaj (S start) c).
      - apply rsis_zzNatLeT_of_le. lia.
      - apply rsis_zzNatLeT_of_le. cbn [length]. lia.
      - exact HfacS. }
    assert (Hstep : rsiQleT (rsi_psi_ub (S start))
                            (rsi_QofZ (acc + cwb_hintUnits c) * rsi_cQ)).
    { apply rsi_le_imp_qleT.
      change (rsi_psi_ub (S start)) with (rsi_psi_ub start + rsi_lambda_ub (S start)).
      pose proof (rsi_qleT_imp_le _ _ Hstart) as H1.
      pose proof (rsi_qleT_imp_le _ _ Hlam) as H2.
      assert (Hdist : (rsi_QofZ (acc + cwb_hintUnits c) * rsi_cQ
                       == rsi_QofZ acc * rsi_cQ
                          + rsi_QofZ (cwb_hintUnits c) * rsi_cQ)%Q).
      { rewrite rsi_QofZ_add_eq. ring. }
      lra. }
    assert (Hmaj' : forall (m : nat) (c' : Z),
      zzNatLeT (S (S start)) m -> zzNatLeT m (S start + length cs') ->
      zzBoolT (cwb_checkFactorZ (Z.of_nat m) (cwb_codeBase c') (cwb_codeExp c')) ->
      rsiQleT (rsi_lambda_ub m) (rsi_QofZ (cwb_hintUnits c') * rsi_cQ)).
    { intros m c' Hlo Hhi Hfc.
      pose proof (rsis_zzNatLeT_imp_le _ _ Hlo) as Hlo'.
      pose proof (rsis_zzNatLeT_imp_le _ _ Hhi) as Hhi'.
      apply (Hmaj m c').
      - apply rsis_zzNatLeT_of_le. lia.
      - apply rsis_zzNatLeT_of_le. cbn [length]. lia.
      - exact Hfc. }
    destruct (IH (S start) win (nz + 1)%Z (acc + cwb_hintUnits c)%Z target
                 (rsi_zEqT_of _ _ HnzS) (rsi_boolT_of _ Htail) Hmaj' Hstep)
      as [Hend Hmid].
    split.
    + replace (start + length (c :: cs'))%nat with (S start + length cs')%nat
        by (cbn [length]; lia).
      exact Hend.
    + intros m Hlo Hhi.
      pose proof (rsis_zzNatLeT_imp_le _ _ Hlo) as Hlo'.
      pose proof (rsis_zzNatLeT_imp_le _ _ Hhi) as Hhi'.
      cbn [length] in Hhi'.
      destruct (Nat.eq_dec m (S start)) as [Heq | Hne].
      * subst m.
        replace (S start - start)%nat with 1%nat by lia.
        cbn [firstn cwb_sumHints].
        rewrite Z.add_0_r.
        exact Hstep.
      * replace (m - start)%nat with (S (m - S start))%nat by lia.
        cbn [firstn cwb_sumHints].
        rewrite Z.add_assoc.
        apply Hmid.
        -- apply rsis_zzNatLeT_of_le. lia.
        -- apply rsis_zzNatLeT_of_le. lia.
Defined.

(* ==================== Section 4. Composed endpoints and window closure over a per-prime pin ==================== *)

(* Given a per-prime pin on [2, 500001], the certified march lifts
   psi_prefix_600 to endpoint brackets at 25600 (acc 296583) and
   500000 (acc 5793100). *)
Theorem hwin_track_psi_endpoints_of_pin :
  (forall p : Z, zzZLeT 2 p -> zzZLeT p 500001 ->
     rsiQleT (rsi_prime_lnub p) (rsi_QofZ (rsi_logUnitsZ p) * rsi_cQ)) ->
  prod (rsiQleT (rsi_psi_ub 25600) (rsi_QofZ 296583 * rsi_cQ))
       (rsiQleT (rsi_psi_ub 500000) (rsi_QofZ 5793100 * rsi_cQ)).
Proof.
  intro Hpin.
  assert (H00 : rsiQleT (rsi_psi_ub 25600) (rsi_QofZ 296583 * rsi_cQ)).
  { rewrite <- cwb_len_00.
    refine (fst (hwin_hintBlock_sound_prefix cwb_hints_00 600 600
                   (Z.of_nat 600) 6919 296583
                   (rsi_zEqT_of _ _ eq_refl) cwb_dec_00 _
                   (fst hwin_track_sound))).
    intros m c Hlo Hhi Hfc.
    pose proof (rsis_zzNatLeT_imp_le _ _ Hhi) as Hhi'.
    rewrite cwb_len_00 in Hhi'.
    assert (H25_500 : (25600 <= 500000)%nat) by (apply Nat.leb_le; vm_compute; reflexivity).
    apply (hwin_hint_majorant_of_pin Hpin m c).
    - apply rsis_zzNatLeT_of_le. lia.
    - exact Hfc. }
  assert (H19 : rsiQleT (rsi_psi_ub 500000) (rsi_QofZ 5793100 * rsi_cQ)).
  { rewrite <- cwb_len_19.
    refine (fst (hwin_hintBlock_sound_prefix cwb_hints_19 25600 600
                   (Z.of_nat 25600) 296583 5793100
                   (rsi_zEqT_of _ _ eq_refl) cwb_dec_19 _ H00)).
    intros m c Hlo Hhi Hfc.
    pose proof (rsis_zzNatLeT_imp_le _ _ Hhi) as Hhi'.
    rewrite cwb_len_19 in Hhi'.
    apply (hwin_hint_majorant_of_pin Hpin m c).
    - apply rsis_zzNatLeT_of_le. exact Hhi'.
    - exact Hfc. }
  exact (H00, H19).
Defined.

(* First half-window [601, 25600] over a per-prime pin on [2, 500001]. *)
Theorem hwin_half1_of_pin :
  (forall p : Z, zzZLeT 2 p -> zzZLeT p 500001 ->
     rsiQleT (rsi_prime_lnub p) (rsi_QofZ (rsi_logUnitsZ p) * rsi_cQ)) ->
  forall m : nat, zzNatLeT 601 m -> zzNatLeT m 25600 ->
    rsiQleT (rsi_psi_ub m) (rsis_slope * rsi_QofN m)%Q.
Proof.
  intros Hpin m Hlo Hhi.
  assert (Hmid : rsiQleT (rsi_psi_ub m)
                   (rsi_QofZ (6919 + cwb_sumHints (firstn (m - 600) cwb_hints_00)) * rsi_cQ)).
  { refine (snd (hwin_hintBlock_sound_prefix cwb_hints_00 600 600
                   (Z.of_nat 600) 6919 296583
                   (rsi_zEqT_of _ _ eq_refl) cwb_dec_00 _
                   (fst hwin_track_sound)) m Hlo _).
    - intros k c Hklo Hkhi Hfc.
      pose proof (rsis_zzNatLeT_imp_le _ _ Hkhi) as Hkhi'.
      rewrite cwb_len_00 in Hkhi'.
      assert (H25_500 : (25600 <= 500000)%nat) by (apply Nat.leb_le; vm_compute; reflexivity).
      apply (hwin_hint_majorant_of_pin Hpin k c).
      + apply rsis_zzNatLeT_of_le. lia.
      + exact Hfc.
    - rewrite cwb_len_00. exact Hhi. }
  pose proof (rsi_qleT_imp_le _ _ Hmid) as H1.
  pose proof (rsi_qleT_imp_le _ _ (hwin_track_guard_half1 m Hlo Hhi)) as H2.
  apply rsi_le_imp_qleT.
  exact (Qle_trans _ _ _ H1 H2).
Defined.

(* Second half-window [25601, 500000] over a per-prime pin on [2, 500001]. *)
Theorem hwin_half2_of_pin :
  (forall p : Z, zzZLeT 2 p -> zzZLeT p 500001 ->
     rsiQleT (rsi_prime_lnub p) (rsi_QofZ (rsi_logUnitsZ p) * rsi_cQ)) ->
  forall m : nat, zzNatLeT 25601 m -> zzNatLeT m 500000 ->
    rsiQleT (rsi_psi_ub m) (rsis_slope * rsi_QofN m)%Q.
Proof.
  intros Hpin m Hlo Hhi.
  pose proof (fst (hwin_track_psi_endpoints_of_pin Hpin)) as H25600.
  assert (HS25600 : (S 25600 = 25601)%nat) by (vm_compute; reflexivity).
  assert (HloS : zzNatLeT (S 25600) m) by (rewrite HS25600; exact Hlo).
  assert (Hmid : rsiQleT (rsi_psi_ub m)
                   (rsi_QofZ (296583 + cwb_sumHints (firstn (m - 25600) cwb_hints_19)) * rsi_cQ)).
  { refine (snd (hwin_hintBlock_sound_prefix cwb_hints_19 25600 600
                   (Z.of_nat 25600) 296583 5793100
                   (rsi_zEqT_of _ _ eq_refl) cwb_dec_19 _ H25600) m HloS _).
    - intros k c Hklo Hkhi Hfc.
      pose proof (rsis_zzNatLeT_imp_le _ _ Hkhi) as Hkhi'.
      rewrite cwb_len_19 in Hkhi'.
      apply (hwin_hint_majorant_of_pin Hpin k c).
      + apply rsis_zzNatLeT_of_le. exact Hkhi'.
      + exact Hfc.
    - rewrite cwb_len_19. exact Hhi. }
  pose proof (rsi_qleT_imp_le _ _ Hmid) as H1.
  pose proof (rsi_qleT_imp_le _ _ (hwin_track_guard_half2 m Hlo Hhi)) as H2.
  apply rsi_le_imp_qleT.
  exact (Qle_trans _ _ _ H1 H2).
Defined.

(* Full window [601, 500000] obtained by joining the two certified
   half-windows at 25600 through psiRange_join. *)
Theorem hwin_window_of_pin :
  (forall p : Z, zzZLeT 2 p -> zzZLeT p 500001 ->
     rsiQleT (rsi_prime_lnub p) (rsi_QofZ (rsi_logUnitsZ p) * rsi_cQ)) ->
  forall m : nat, zzNatLeT 601 m -> zzNatLeT m 500000 ->
    rsiQleT (rsi_psi_ub m) (rsis_slope * rsi_QofN m)%Q.
Proof.
  intro Hpin.
  assert (HS25600 : (S 25600 = 25601)%nat) by (vm_compute; reflexivity).
  apply (psiRange_join 600 25600 500000).
  - exact (hwin_half1_of_pin Hpin).
  - intros m Hlo Hhi.
    rewrite HS25600 in Hlo.
    exact (hwin_half2_of_pin Hpin m Hlo Hhi).
Defined.
