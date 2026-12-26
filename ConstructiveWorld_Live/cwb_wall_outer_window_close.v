(* ===================================================================== *)
(* File        : cwb_wall_outer_window_close.v                           *)
(* Mission. Aggregation head leaf of the outer window: the pure-N lcm   *)
(*   fold outer_lcm_fold_N, the 64-power transfer kit                   *)
(*   (outer_xfer_pow_base_le_N, outer_xfer_N64), the xfer theorem       *)
(*   outer_xfer_lcm64_N and the two closing faces                       *)
(*   (outer_wall_full_of_psi, outer_lcm65_of_psi); carries the seven    *)
(*   Print Assumptions audit lines of the monolith. Downstream          *)
(*   consumers import this leaf.                                        *)
(* Source. Lines 714-892 of the retired monolith                       *)
(*   cwb_wall_outer_window.v (892 lines, 42 statements), split into     *)
(*   five leaves; statement faces migrate verbatim.                     *)
(* Dependencies. Leaf deps: cwb_wall_outer_window_defs                  *)
(*   (outer_scanB, outer_budget_N), cwb_wall_outer_window_nbridge       *)
(*   (outer_ZtoN_of_nat), cwb_wall_outer_window_lcm_bridge              *)
(*   (outer_lcm_jump, outer_ppow_cap_N, outer_hl_bridge),               *)
(*   cwb_wall_outer_window_pow_bridge (the pow kit); wall-family        *)
(*   imports supply bridge_ppow_baseZ and wallcp89_swap_transport.      *)
(* Constructivity. Pure constructive face over nat, Z, N and Q; no       *)
(*   Reals and no classical imports; kernel-closed (Print Assumptions   *)
(*   clean); coqc 9.3.0 rc=0, vo magic 436f7121 000160bc, .vo newer     *)
(*   than source; registered in order.txt and _CoqProject.              *)
(* Build. coqc 9.3.0, -native-compiler no -q, -Q tree mapping; rc=0     *)
(*   gate, .vo newer than source; custodian: wall9 landing line.        *)
(* ===================================================================== *)

From Stdlib Require Import Bool List PeanoNat Lia Lqa.
From Stdlib Require Import ZArith NArith QArith.QArith.

Require Import cwb_rs_induct_close.
Require Import cwb_rs_induct_leaf_analytic.
Require Import cp89n_div_kit.
Require Import cp89c_s6_leaf_fseg_upper.
Require Import cwb_wall_cp89.
Require Import cwb_wall_rs12.
Require Import cwb_wall_outer_ppow.
Require Import cwb_wall_outer_strip_base.
Require Import cwb_wall_outer_strip1024.
Require Import cwb_wall_outer_window_defs.
Require Import cwb_wall_outer_window_nbridge.
Require Import cwb_wall_outer_window_lcm_bridge.
Require Import cwb_wall_outer_window_pow_bridge.

Local Open Scope Q_scope.

Theorem outer_lcm_fold_N : forall m : N,
  (N.pow (lcm_upto m) outer_B
   <= N.pow 2%N (Z.to_N (outer_scanB (N.to_nat m))))%N.
Proof.
  induction m as [| m IH] using N.peano_ind.
  - unfold lcm_upto. cbn [lcm_nat N.to_nat].
    rewrite N.pow_1_l.
    cbn [N.to_nat outer_scanB Z.to_N].
    rewrite N.pow_0_r. apply N.le_refl.
  - rewrite N2Nat.inj_succ.
    assert (Hsc : (Z.to_N (outer_scanB (S (N.to_nat m)))
                   = Z.to_N (outer_scanB (N.to_nat m))
                     + Z.to_N (outer_step_bits (S (N.to_nat m))))%N).
    { cbn [outer_scanB].
      apply Z2N.inj_add.
      - pose proof (outer_scanB_ge0 (N.to_nat m)). lia.
      - pose proof (outer_step_bits_ge0 (S (N.to_nat m))). lia. }
    destruct (outer_lcm_jump m) as [HeqL | [p [e [Hp [He1 [Hpow Hle]]]]]].
    + rewrite HeqL.
      apply (N.le_trans _ (N.pow 2%N (Z.to_N (outer_scanB (N.to_nat m))))).
      * exact IH.
      * apply N.pow_le_mono_r; [lia |].
        rewrite Hsc.
        pose proof (outer_step_bits_ge0 (S (N.to_nat m))). lia.
    + assert (Hbase : rsi_baseZ (S (N.to_nat m)) = Some (Z.of_N p)).
      { rewrite <- N2Nat.inj_succ, Hpow.
        exact (bridge_ppow_baseZ p e Hp He1). }
      assert (Hstep : outer_step_bits (S (N.to_nat m))
                      = outer_capB outer_B (Z.of_N p))
        by (apply (outer_step_bits_at (S (N.to_nat m)) (Z.of_N p) Hbase)).
      rewrite Hstep in Hsc.
      apply (N.le_trans _ (N.pow (lcm_upto m * p) outer_B)).
      * exact (outer_pow_le_mono_base (lcm_upto (N.succ m))
                 (lcm_upto m * p) outer_B Hle).
      * pose proof (outer_ppow_cap_N p Hp) as Hpc.
        rewrite outer_pow_mul_base.
        apply (N.le_trans _
                 (N.pow (lcm_upto m) outer_B
                  * N.pow 2%N (Z.to_N (outer_capB outer_B (Z.of_N p))))%N).
        -- apply N.mul_le_mono; [apply N.le_refl | exact Hpc].
        -- rewrite Hsc, (N.pow_add_r 2%N (Z.to_N (outer_scanB (N.to_nat m)))
             (Z.to_N (outer_capB outer_B (Z.of_N p)))).
           apply N.mul_le_mono; [exact IH | apply N.le_refl].
Qed.

(* ==================== Section 6. The 64-power xfer (G5-2) ==================== *)

Lemma outer_xfer_pow_base_le_N : forall a c b : N,
  (N.pow a b <= N.pow c b)%N -> (0 < b)%N -> (a <= c)%N.
Proof.
  intros a c b Hle Hb.
  destruct (N.le_gt_cases a c) as [Hac | Hca].
  - exact Hac.
  - exfalso.
    assert (Hcb0 : c <> 0%N).
    { intro Hc0. rewrite Hc0 in Hca, Hle.
      assert (Hbf : b = N.succ (N.pred b)) by (symmetry; apply N.succ_pred; lia).
      rewrite Hbf in Hle.
      assert (Hz : (N.pow 0%N (N.succ (N.pred b)) = 0%N)%N) by (rewrite (cp89c_pow_succ 0%N (N.pred b)); ring).
      rewrite Hz in Hle.
      assert (Ha0 : a <> 0%N) by lia.
      pose proof (N.pow_nonzero a (N.succ (N.pred b)) Ha0) as Hnz.
      lia. }
    destruct (N.eq_dec (N.pred b) 0%N) as [Ep0 | Ep0].
    + assert (Hbf : b = N.succ (N.pred b)) by (symmetry; apply N.succ_pred; lia).
      rewrite Ep0 in Hbf. cbn in Hbf.
      rewrite Hbf, !N.pow_1_r in Hle. lia.
    + assert (Hcb1 : (0 < N.pow c (N.pred b))%N).
      { pose proof (N.pow_nonzero c (N.pred b) Hcb0) as Hnz. lia. }
      assert (Hmono : (N.pow c (N.pred b) <= N.pow a (N.pred b))%N).
      { apply N.pow_le_mono_l. lia. }
      assert (Hbf : b = N.succ (N.pred b)) by (symmetry; apply N.succ_pred; lia).
      assert (Hst : (N.pow c b < N.pow a b)%N).
      { rewrite Hbf, (N.pow_succ_r c (N.pred b) (N.le_0_l (N.pred b))),
                (N.pow_succ_r a (N.pred b) (N.le_0_l (N.pred b))).
        apply (N.lt_le_trans (c * N.pow c (N.pred b))%N
                             (a * N.pow c (N.pred b))%N).
        - rewrite (N.mul_comm c (N.pow c (N.pred b))).
          rewrite (N.mul_comm a (N.pow c (N.pred b))).
          apply (proj1 (N.mul_lt_mono_pos_l (N.pow c (N.pred b)) c a Hcb1)).
          exact Hca.
        - rewrite (N.mul_comm a (N.pow c (N.pred b))),
                  (N.mul_comm a (N.pow a (N.pred b))).
          apply N.mul_le_mono_r. exact Hmono. }
      lia.
Qed.

Lemma outer_xfer_N64 : forall k : N, N.pow 2%N (6 * k) = N.pow 64%N k.
Proof.
  intros k. rewrite outer_pow_expo_mul.
  change (N.pow 2%N 6) with 64%N. reflexivity.
Qed.

Theorem outer_xfer_lcm64_N : forall n : nat, (1 <= n)%nat ->
  rsiQleT (rsi_psi_ub (4 * n)) (rsi_QofN (4 * n) * rsil_c0)%Q ->
  hl_le_t (hl_lcm_upto (4 * n)) (Nat.pow 64 n).
Proof.
  intros n Hn Hq.
  apply hl_le_to_le_t.
  pose proof (outer_hl_bridge (4 * n)) as Hhb.
  rewrite Hhb.
  pose proof (outer_lcm_fold_N (N.of_nat (4 * n))) as Hfold.
  rewrite Nat2N.id in Hfold.
  pose proof (outer_budget_N n Hq) as Hbud.
  assert (Hex : (Z.to_N (outer_scanB (4 * n))
                 <= Z.to_N (6 * 1024 * Z.of_nat n))%N).
  { apply (proj1 (Z2N.inj_le (outer_scanB (4 * n)) (6 * 1024 * Z.of_nat n)
                     ltac:(pose proof (outer_scanB_ge0 (4 * n)); lia)
                     ltac:(lia))).
    exact Hbud. }
  rewrite <- (Nat2N.id (Nat.pow 64 n)).
  apply (outer_Nto_nat_mono (lcm_upto (N.of_nat (4 * n)))
           (N.of_nat (Nat.pow 64 n))).
  apply (N.le_trans _ (N.pow 64%N (N.of_nat n))).
  - apply (outer_xfer_pow_base_le_N (lcm_upto (N.of_nat (4 * n)))
             (N.pow 64%N (N.of_nat n)) outer_B).
    + apply (N.le_trans _ (N.pow 2%N (Z.to_N (6 * 1024 * Z.of_nat n)))).
      * apply (N.le_trans _ (N.pow 2%N (Z.to_N (outer_scanB (4 * n))))).
        -- exact Hfold.
        -- apply N.pow_le_mono_r; [lia | exact Hex].
      * unfold outer_B.
        rewrite <- outer_xfer_N64.
        rewrite <- outer_pow_expo_mul.
        replace (Z.to_N (6 * 1024 * Z.of_nat n))
          with (6 * N.of_nat n * 1024)%N
          by (replace (6 * 1024 * Z.of_nat n)%Z
                with (Z.of_nat (6 * 1024 * n))
                by (rewrite !Nat2Z.inj_mul; lia);
              rewrite outer_ZtoN_of_nat; lia).
        apply N.le_refl.
    + unfold outer_B. lia.
  - rewrite outer_nat_pow_transfer. apply N.le_refl.
Qed.

(* ==================== Section 7. The two closing faces (G5-3) ==================== *)

Theorem outer_wall_full_of_psi :
  (forall n : nat, zzNatLeT 1 n ->
    rsiQleT (rsi_psi_ub n) (rsi_QofN n * rsil_c0)%Q) ->
  wall_S_rs12_form.
Proof.
  intros Hpsi n Hn3001.
  apply wallcp89_swap_transport.
  apply (outer_xfer_lcm64_N n).
  - lia.
  - apply Hpsi.
    unfold zzNatLeT.
    assert (Hleb : Nat.leb 1 (4 * n) = true) by (apply Nat.leb_le; lia).
    rewrite Hleb. exact rsiId_refl.
Qed.

Theorem outer_lcm65_of_psi : forall n : nat, (1 <= n)%nat ->
  rsiQleT (rsi_psi_ub (4 * n)) (rsi_QofN (4 * n) * rsil_c0)%Q ->
  (lcm_upto (N.of_nat (4 * n)) <= N.pow 65%N (N.of_nat n))%N.
Proof.
  intros n Hn Hq.
  pose proof (outer_xfer_lcm64_N n Hn Hq) as Hx.
  apply hl_le_t_to_le in Hx.
  rewrite outer_hl_bridge in Hx.
  assert (H1 : (lcm_upto (N.of_nat (4 * n)) <= N.of_nat (Nat.pow 64 n))%N).
  { pose proof (cp89f_nat_inj_le (N.to_nat (lcm_upto (N.of_nat (4 * n))))
                   (Nat.pow 64 n) Hx) as Hx2.
    rewrite N2Nat.id in Hx2. exact Hx2. }
  apply (N.le_trans _ (N.of_nat (Nat.pow 64 n))).
  - exact H1.
  - rewrite outer_nat_pow_transfer.
    apply (outer_pow_le_mono_base 64%N 65%N (N.of_nat n)).
    lia.
Qed.

(* ==================== Section 8. Assumption audit ==================== *)

Print Assumptions outer_splice_psi.
Print Assumptions outer_budget_N.
Print Assumptions outer_lcm_jump.
Print Assumptions outer_lcm_fold_N.
Print Assumptions outer_xfer_lcm64_N.
Print Assumptions outer_wall_full_of_psi.
Print Assumptions outer_lcm65_of_psi.
