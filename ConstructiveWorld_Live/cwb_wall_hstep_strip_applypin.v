(* ===================================================================== *)
(* File        : cwb_wall_hstep_strip_applypin.v                         *)
(* Mission. Strip application and the full-range per-prime logarithm     *)
(*   pin: the rearrangement lemma hstep_Z_mul3_perm, the half            *)
(*   bound hstep_strip_t_le_half, the per-strip application lemma        *)
(*   hstep_strip_apply, and the unconditional export                     *)
(*   hstep_prime_lnub_B for every integer p >= 2; the original           *)
(*   assumption audit block is kept verbatim at the end.                 *)
(* Dependencies. Stdlib List, Bool, QArith.QArith, ZArith, PeanoNat,     *)
(*   Lia, Lqa; cwb_wall_hstep_strip_basez,                               *)
(*   cwb_wall_hstep_strip_sqcert, cwb_wall_hstep_strip_b20p,             *)
(*   cwb_wall_hstep_strip_chunks; cwb_rs_induct_close                    *)
(*   (rsi_prime_lnub, rsi_tq_p, the rsi_atanhQ and rsi_merc              *)
(*   and rsi_ln2 lemma families, the rsi_QofZ family,                    *)
(*   rsi_Qred_le, order bridges, zzBoolT, zzZLeT);                       *)
(*   cwb_wall_hwin_leaf (hwin_strip_t, hwin_B20p,                        *)
(*   hwin_B20p_mono, hwin_carrier_le, hwin_QofZ_le,                      *)
(*   hwin_QofZ_mul, hwin_Qmult_pos).                                     *)
(* Constructivity. Pure constructive logic over nat, Z, positive, Q;     *)
(*   no Reals or classical imports; kernel-closed with complete          *)
(*   kernel-checked proofs; transparent Defined throughout.              *)
(* Build. coqc 9.3.0, -q -native-compiler no -bytecode-compiler yes,     *)
(*   -Q mapping ConstructiveWorld_Live to the empty root; gate rc=0,     *)
(*   header magic 436f7121 000160bc, Print Assumptions Closed.           *)
(* ===================================================================== *)


From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
From Stdlib Require Import Lqa.
Require Import cwb_wall_hstep_strip_basez.
Require Import cwb_wall_hstep_strip_sqcert.
Require Import cwb_wall_hstep_strip_b20p.
Require Import cwb_wall_hstep_strip_chunks.
Require Import cwb_rs_induct_close.
Require Import cwb_wall_hwin_leaf.


(* ==================== Section 3: strip application & full-range per-prime pin ==================== *)

Lemma hstep_Z_mul3_perm : forall a b c : Z, (a * (b * c) = b * (c * a))%Z.
Proof. intros a b c. ring. Defined.

Lemma hstep_strip_t_le_half : forall N D : Z,
  (0 < D)%Z -> (D <= N)%Z -> (2 * (N - D) <= N + D)%Z ->
  (hwin_strip_t N D <= Qmake 1 2)%Q.
Proof.
  intros N D HD HDN Hle.
  unfold hwin_strip_t, Qdiv.
  assert (Hdp : (0 < rsi_QofZ (N + D)%Z)%Q)
    by (unfold rsi_QofZ, Qlt; cbn [Qnum Qden]; lia).
  assert (Hdnz : (~ rsi_QofZ (N + D)%Z == 0)%Q)
    by (intro Hz; apply (Qlt_not_eq 0 _ Hdp); symmetry; exact Hz).
  assert (H2p : (0 < rsi_QofZ (N + D)%Z * (2 # 1))%Q)
    by (apply hwin_Qmult_pos; [exact Hdp | unfold Qlt; cbn; lia]).
  apply (proj1 (Qmult_le_r _ _ (rsi_QofZ (N + D)%Z * (2 # 1))%Q H2p)).
  assert (EL : ((rsi_QofZ (N - D)%Z * / rsi_QofZ (N + D)%Z) * (rsi_QofZ (N + D)%Z * (2 # 1))
                == rsi_QofZ (2 * (N - D))%Z)%Q).
  { rewrite hwin_QofZ_mul. change (rsi_QofZ 2%Z) with (2 # 1)%Q. field. exact Hdnz. }
  assert (ER : ((Qmake 1 2) * (rsi_QofZ (N + D)%Z * (2 # 1)) == rsi_QofZ (N + D)%Z)%Q)
    by field.
  rewrite EL, ER.
  apply hwin_QofZ_le. exact Hle.
Defined.

Lemma hstep_strip_apply : forall p r N D : Z,
  (2 <= p)%Z ->
  Z.log2 (Z.pow p hstep_B) = (hstep_B * Z.log2 p + r)%Z ->
  (0 <= r < hstep_B)%Z ->
  hstep_strip_check r N D = true ->
  (rsi_prime_lnub p
   <= rsi_QofZ (Z.log2 (Z.pow p hstep_B) + 1)%Z
      * (hstep_c_strip / rsi_QofZ hstep_B))%Q.
Proof.
  intros p r N D Hp2 Hreq [Hr0 HrB] Hchk.
  unfold hstep_strip_check in Hchk.
  apply Bool.andb_true_iff in Hchk. destruct Hchk as [HD_b Hchk1].
  apply Bool.andb_true_iff in Hchk1. destruct Hchk1 as [HDN_b Hchk2].
  apply Bool.andb_true_iff in Hchk2. destruct Hchk2 as [Ht12_b Hchk3].
  apply Bool.andb_true_iff in Hchk3. destruct Hchk3 as [Hpow_b Hb20_b].
  apply Z.ltb_lt in HD_b.
  apply Z.leb_le in HDN_b.
  apply Z.leb_le in Ht12_b.
  pose proof (hstep_pow512_check_sound r N D Hr0 ltac:(lia) ltac:(lia) Hpow_b) as Hpow.
  pose proof (hstep_b20p_check_sound r N D HD_b HDN_b Hb20_b) as HB20.
  pose proof (hstep_strip_t_le_half N D HD_b HDN_b Ht12_b) as Ht12.
  set (l := Z.log2 p) in *.
  assert (Hp0 : (0 < p)%Z) by lia.
  assert (Hl0 : (0 <= l)%Z) by (unfold l; apply Z.log2_nonneg).
  assert (H2l_pos : (0 < Z.pow 2 l)%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (HpB_pos : (0 < Z.pow p hstep_B)%Z)
    by (apply Z.pow_pos_nonneg; [exact Hp0 | unfold hstep_B; lia]).
  destruct (Z.log2_spec (Z.pow p hstep_B) HpB_pos) as [_ HpB_hi].
  assert (Hpow_split :
    (Z.pow 2 (Z.succ (Z.log2 (Z.pow p hstep_B)))
     = Z.pow (Z.pow 2 l) hstep_B * Z.pow 2 (r + 1))%Z).
  { rewrite Hreq.
    replace (Z.succ (hstep_B * l + r))%Z with (hstep_B * l + (r + 1))%Z by lia.
    rewrite (Z.pow_add_r 2 (hstep_B * l)%Z (r + 1)%Z) by (unfold hstep_B in *; lia).
    rewrite (Z.mul_comm hstep_B l), Z.pow_mul_r by (unfold hstep_B in *; lia).
    reflexivity. }
  rewrite Hpow_split in HpB_hi.
  assert (HDB_pos : (0 < Z.pow D hstep_B)%Z)
    by (apply Z.pow_pos_nonneg; [exact HD_b | unfold hstep_B; lia]).
  assert (H2lB_nn : (0 <= Z.pow (Z.pow 2 l) hstep_B)%Z)
    by (apply Z.pow_nonneg; lia).
  assert (Hpow_lt : (Z.pow (D * p)%Z hstep_B < Z.pow (N * Z.pow 2 l)%Z hstep_B)%Z).
  { rewrite Z.pow_mul_l, Z.pow_mul_l.
    assert (H1 : (Z.pow D hstep_B * Z.pow p hstep_B
                  < Z.pow D hstep_B * (Z.pow (Z.pow 2 l) hstep_B * Z.pow 2 (r + 1)))%Z).
    { apply (proj1 (Z.mul_lt_mono_pos_l _ _ _ HDB_pos)). exact HpB_hi. }
    rewrite hstep_Z_mul3_perm in H1.
    assert (H2 : (Z.pow (Z.pow 2 l) hstep_B * (Z.pow 2 (r + 1) * Z.pow D hstep_B)
                  <= Z.pow (Z.pow 2 l) hstep_B * Z.pow N hstep_B)%Z).
    { apply (Z.mul_le_mono_nonneg_l _ _ _ H2lB_nn). exact Hpow. }
    rewrite (Z.mul_comm (Z.pow (Z.pow 2 l) hstep_B) (Z.pow N hstep_B)) in H2.
    exact (Z.lt_le_trans _ _ _ H1 H2). }
  assert (HDp_le : (D * p <= N * Z.pow 2 l)%Z).
  { destruct (Z_le_gt_dec (D * p)%Z (N * Z.pow 2 l)%Z) as [Hle | Hgt].
    - exact Hle.
    - exfalso.
      assert (Ha0 : (0 <= N * Z.pow 2 l)%Z) by (apply Z.mul_nonneg_nonneg; lia).
      pose proof (Z.pow_lt_mono_l (N * Z.pow 2 l)%Z (D * p)%Z hstep_B
                    ltac:(unfold hstep_B; lia) ltac:(lia)) as Hcontra.
      exact (Z.lt_asymm _ _ Hpow_lt Hcontra). }
  assert (Htq_le : (rsi_tq_p p <= hwin_strip_t N D)%Q).
  { unfold rsi_tq_p, hwin_strip_t, Qdiv. fold l.
    assert (Hbp : (0 < rsi_QofZ (p + Z.pow 2 l)%Z)%Q)
      by (unfold rsi_QofZ, Qlt; cbn [Qnum Qden]; lia).
    assert (Hdp : (0 < rsi_QofZ (N + D)%Z)%Q)
      by (unfold rsi_QofZ, Qlt; cbn [Qnum Qden]; lia).
    assert (Hbnz : (~ rsi_QofZ (p + Z.pow 2 l)%Z == 0)%Q)
      by (intro Hz; apply (Qlt_not_eq 0 _ Hbp); symmetry; exact Hz).
    assert (Hdnz : (~ rsi_QofZ (N + D)%Z == 0)%Q)
      by (intro Hz; apply (Qlt_not_eq 0 _ Hdp); symmetry; exact Hz).
    assert (Hbdp : (0 < rsi_QofZ (p + Z.pow 2 l)%Z * rsi_QofZ (N + D)%Z)%Q)
      by (apply hwin_Qmult_pos; assumption).
    apply (proj1 (Qmult_le_r _ _ (rsi_QofZ (p + Z.pow 2 l)%Z * rsi_QofZ (N + D)%Z)%Q Hbdp)).
    assert (EL : ((rsi_QofZ (p - Z.pow 2 l)%Z * / rsi_QofZ (p + Z.pow 2 l)%Z)
                  * (rsi_QofZ (p + Z.pow 2 l)%Z * rsi_QofZ (N + D)%Z)
                  == rsi_QofZ ((p - Z.pow 2 l) * (N + D))%Z)%Q).
    { rewrite hwin_QofZ_mul. field. exact Hbnz. }
    assert (ER : ((rsi_QofZ (N - D)%Z * / rsi_QofZ (N + D)%Z)
                  * (rsi_QofZ (p + Z.pow 2 l)%Z * rsi_QofZ (N + D)%Z)
                  == rsi_QofZ ((N - D) * (p + Z.pow 2 l))%Z)%Q).
    { rewrite hwin_QofZ_mul. field. exact Hdnz. }
    rewrite EL, ER.
    apply hwin_QofZ_le.
    assert (Hdiff : ((N - D) * (p + Z.pow 2 l) - (p - Z.pow 2 l) * (N + D)
                     = 2 * (N * Z.pow 2 l - D * p))%Z) by ring.
    clear - HDp_le Hdiff. lia. }
  assert (Hcar : (rsi_atanhQ_sum 20 (rsi_tq_p p) + rsi_atanhQ_tail 20 (rsi_tq_p p)
                  <= hwin_B20p (rsi_tq_p p))%Q).
  { apply rsi_qleT_imp_le.
    apply (hwin_carrier_le p).
    unfold zzZLeT. rewrite (proj2 (Z.leb_le 1%Z p) ltac:(lia)). exact rsiId_refl. }
  assert (Hmono : (hwin_B20p (rsi_tq_p p) <= hwin_B20p (hwin_strip_t N D))%Q).
  { apply rsi_qleT_imp_le.
    apply (hwin_B20p_mono (rsi_tq_p p) (hwin_strip_t N D)).
    - apply rsi_le_imp_qleT. apply rsi_tq_p_ge0. exact Hp0.
    - apply rsi_le_imp_qleT. exact Htq_le.
    - apply rsi_le_imp_qleT. exact Ht12. }
  assert (Hatanh : (2 * (rsi_atanhQ_sum 20 (rsi_tq_p p) + rsi_atanhQ_tail 20 (rsi_tq_p p))
                    <= rsi_QofZ (r + 1)%Z * (hstep_c_strip / rsi_QofZ hstep_B))%Q).
  { assert (Hle_b : (rsi_atanhQ_sum 20 (rsi_tq_p p) + rsi_atanhQ_tail 20 (rsi_tq_p p)
                     <= hwin_B20p (hwin_strip_t N D))%Q)
      by exact (Qle_trans _ _ _ Hcar Hmono).
    assert (Hnonneg : (0 <= rsi_atanhQ_sum 20 (rsi_tq_p p) + rsi_atanhQ_tail 20 (rsi_tq_p p))%Q).
    { pose proof (rsi_atanhQ_sum_pos 20 (rsi_tq_p p) (rsi_tq_p_ge0 p Hp0)) as Hs0.
      pose proof (rsi_atanhQ_tail_pos 20 (rsi_tq_p p) (rsi_tq_p_ge0 p Hp0) (rsi_tq_p_lt1 p Hp0)) as Ht0.
      apply (Qle_trans 0%Q (0 + 0)%Q _ ltac:(unfold Qplus, Qle; cbn; lia)
               (rsi_Qplus_le_compat _ _ _ _ Hs0 Ht0)). }
    assert (H2b : (2 * (rsi_atanhQ_sum 20 (rsi_tq_p p) + rsi_atanhQ_tail 20 (rsi_tq_p p))
                   <= 2 * hwin_B20p (hwin_strip_t N D))%Q).
    { apply (Qmult_le_compat_nonneg 2%Q 2%Q _ _).
      - split; [unfold Qle; cbn; lia | apply Qle_refl].
      - split; [exact Hnonneg | exact Hle_b]. }
    exact (Qle_trans _ _ _ H2b HB20). }
  assert (Hln2 : (rsi_QofZ l * rsi_ln2_hi
                  <= rsi_QofZ (hstep_B * l)%Z * (hstep_c_strip / rsi_QofZ hstep_B))%Q).
  { pose proof (rsi_qleT_imp_le _ _ rsi_ln2_ub_pin) as Hpin.
    assert (H693 : (Qmake 693148 1000000 <= hstep_c_strip)%Q)
      by (unfold hstep_c_strip, Qle; cbn; lia).
    assert (HBc : (hstep_c_strip == rsi_QofZ hstep_B * (hstep_c_strip / rsi_QofZ hstep_B))%Q)
      by (unfold hstep_c_strip, hstep_B, rsi_QofZ, Qdiv, Qinv, Qmult, Qeq; cbn; lia).
    assert (Hmul : (rsi_QofZ l * rsi_ln2_hi
                    <= rsi_QofZ l * (rsi_QofZ hstep_B * (hstep_c_strip / rsi_QofZ hstep_B)))%Q).
    { apply (Qmult_le_compat_nonneg (rsi_QofZ l) (rsi_QofZ l)
               rsi_ln2_hi (rsi_QofZ hstep_B * (hstep_c_strip / rsi_QofZ hstep_B))%Q).
      - split; [apply rsi_QofZ_pos; exact Hl0 | apply Qle_refl].
      - split.
        + pose proof (rsi_qleT_imp_le _ _ rsi_merc_pos) as Hm0.
          pose proof (rsi_qleT_imp_le _ _ rsi_ln2_pair_valid) as Hpv.
          unfold rsi_ln2_lo in Hpv.
          exact (Qle_trans 0%Q (rsi_merc_half 40) rsi_ln2_hi Hm0 Hpv).
        + exact (Qle_trans rsi_ln2_hi (Qmake 693148 1000000) _
                   Hpin (Qle_trans _ hstep_c_strip _ H693 (rsi_qeq_imp_le _ _ HBc))). }
    assert (Hassoc : (rsi_QofZ l * (rsi_QofZ hstep_B * (hstep_c_strip / rsi_QofZ hstep_B))
                      == rsi_QofZ (hstep_B * l)%Z * (hstep_c_strip / rsi_QofZ hstep_B))%Q).
    { rewrite hwin_QofZ_mul. ring. }
    exact (Qle_trans _ _ _ Hmul (rsi_qeq_imp_le _ _ Hassoc)). }
  unfold rsi_prime_lnub.
  apply rsi_Qred_le.
  fold l.
  assert (Hunits : (rsi_QofZ (hstep_B * l)%Z * (hstep_c_strip / rsi_QofZ hstep_B)
                    + rsi_QofZ (r + 1)%Z * (hstep_c_strip / rsi_QofZ hstep_B)
                    == rsi_QofZ (Z.log2 (Z.pow p hstep_B) + 1)%Z
                       * (hstep_c_strip / rsi_QofZ hstep_B))%Q).
  { rewrite Hreq.
    replace (hstep_B * l + r + 1)%Z with (hstep_B * l + (r + 1))%Z by lia.
    rewrite (rsi_QofZ_add_eq (hstep_B * l)%Z (r + 1)%Z). ring. }
  exact (Qle_trans _
           (rsi_QofZ (hstep_B * l)%Z * (hstep_c_strip / rsi_QofZ hstep_B)
            + rsi_QofZ (r + 1)%Z * (hstep_c_strip / rsi_QofZ hstep_B))%Q _
           (rsi_Qplus_le_compat _ _ _ _ Hln2 Hatanh)
           (rsi_qeq_imp_le _ _ Hunits)).
Defined.

Theorem hstep_prime_lnub_B : forall p : Z,
  (2 <= p)%Z ->
  (rsi_prime_lnub p
   <= rsi_QofZ (Z.log2 (Z.pow p hstep_B) + 1)%Z
      * (hstep_c_strip / rsi_QofZ hstep_B))%Q.
Proof.
  intros p Hp2.
  set (l := Z.log2 p).
  set (r := (Z.log2 (Z.pow p hstep_B) - hstep_B * l)%Z).
  assert (Hp0 : (0 < p)%Z) by lia.
  assert (Hl0 : (0 <= l)%Z) by (unfold l; apply Z.log2_nonneg).
  assert (HpB_pos : (0 < Z.pow p hstep_B)%Z)
    by (apply Z.pow_pos_nonneg; [exact Hp0 | unfold hstep_B; lia]).
  destruct (Z.log2_spec p Hp0) as [Hp_lo Hp_hi].
  fold l in Hp_lo, Hp_hi.
  destruct (Z.log2_spec (Z.pow p hstep_B) HpB_pos) as [HpB_lo HpB_hi].
  assert (Hr0 : (0 <= r)%Z).
  { unfold r.
    destruct (Z_le_gt_dec (hstep_B * l)%Z (Z.log2 (Z.pow p hstep_B))) as [Hle | Hgt].
    - lia.
    - exfalso.
      assert (Hpow_lo : (Z.pow 2 (hstep_B * l) <= Z.pow p hstep_B)%Z).
      { rewrite (Z.mul_comm hstep_B l), Z.pow_mul_r by (unfold hstep_B; lia).
        apply Z.pow_le_mono_l. split; [apply Z.pow_nonneg; lia | exact Hp_lo]. }
      assert (Hsucc : (Z.succ (Z.log2 (Z.pow p hstep_B)) <= hstep_B * l)%Z) by lia.
      pose proof (Z.pow_le_mono_r 2%Z _ _ ltac:(lia) Hsucc) as Hstep.
      exact (Z.lt_irrefl (Z.pow p hstep_B)
               (Z.lt_le_trans _ _ _ HpB_hi (Z.le_trans _ _ _ Hstep Hpow_lo))). }
  assert (HrB : (r < hstep_B)%Z).
  { unfold r.
    destruct (Z_lt_ge_dec (Z.log2 (Z.pow p hstep_B)) (hstep_B * (l + 1))%Z) as [Hlt | Hge].
    - unfold hstep_B in *. lia.
    - exfalso.
      assert (Hpow_hi : (Z.pow p hstep_B < Z.pow 2 (hstep_B * (l + 1)))%Z).
      { rewrite (Z.mul_comm hstep_B (l + 1)%Z), Z.pow_mul_r by (unfold hstep_B; lia).
        apply Z.pow_lt_mono_l; [unfold hstep_B; lia |].
        split; [lia |].
        replace (l + 1)%Z with (Z.succ l)%Z by lia. exact Hp_hi. }
      assert (Hge' : (hstep_B * (l + 1) <= Z.log2 (Z.pow p hstep_B))%Z) by lia.
      pose proof (Z.pow_le_mono_r 2%Z _ _ ltac:(lia) Hge') as Hstep.
      exact (Z.lt_irrefl (Z.pow p hstep_B)
               (Z.lt_le_trans _ _ _ Hpow_hi (Z.le_trans _ _ _ Hstep HpB_lo))). }
  set (k := Z.to_nat r).
  assert (Hk_lt : (k < length hstep_strip_table)%nat).
  { rewrite hstep_strip_table_len.
    apply (proj2 (Nat2Z.inj_lt k 512%nat)).
    unfold k. rewrite Z2Nat.id by exact Hr0.
    change (Z.of_nat 512) with hstep_B. exact HrB. }
  destruct (nth_error hstep_strip_table k) as [[N D] |] eqn:Enth.
  - pose proof (hstep_check_all_nth hstep_strip_table 0%Z k N D
                  hstep_strips_ok_bool Enth) as Hchk.
    rewrite Z.add_0_l in Hchk.
    unfold k in Hchk. rewrite Z2Nat.id in Hchk by exact Hr0.
    apply (hstep_strip_apply p r N D Hp2); [| split; assumption | exact Hchk].
    unfold r, l. lia.
  - exfalso.
    exact (proj2 (nth_error_Some hstep_strip_table k) Hk_lt Enth).
Defined.

(* ==================== Section 4: assumption audit ==================== *)

Print Assumptions hstep_is_primeZ_to_nat.
Print Assumptions hstep_baseZ_spec_pow.
Print Assumptions hstep_baseZ_to_Lambda.
Print Assumptions hstep_strips_ok.
Print Assumptions hstep_strip_apply.
Print Assumptions hstep_prime_lnub_B.
