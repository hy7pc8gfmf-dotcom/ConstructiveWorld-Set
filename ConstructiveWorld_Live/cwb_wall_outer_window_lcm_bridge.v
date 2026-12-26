(* ===================================================================== *)
(* File        : cwb_wall_outer_window_lcm_bridge.v                      *)
(* Mission. lcm_upto bridge and the per-step jump: the hl_lcm_upto      *)
(*   bridge, the lcm successor step, the coprime-split-or-prime-power   *)
(*   dichotomy (outer_coprime_split_or_ppow), the lcm jump dichotomy    *)
(*   (outer_lcm_jump) and the prime-power exponent cap                  *)
(*   (outer_ppow_cap_N).                                                *)
(* Source. Lines 455-656 of the retired monolith                       *)
(*   cwb_wall_outer_window.v (892 lines, 42 statements), split into     *)
(*   five leaves; statement faces migrate verbatim.                     *)
(* Dependencies. Leaf deps: cwb_wall_outer_window_defs                  *)
(*   (outer_capB_ge0), cwb_wall_outer_window_nbridge (the gcd/lcm       *)
(*   transfer kit). Wall-family imports supply lcm_upto,                *)
(*   divide_lcm_upto, cp89c_primespec and outer_ppow_cap.               *)
(* Constructivity. Pure constructive face over nat, Z and N; no Reals and*)
(*   no classical imports; kernel-closed (Print Assumptions clean);     *)
(*   coqc 9.3.0 rc=0, vo magic 436f7121 000160bc, .vo newer than        *)
(*   source; registered in order.txt and _CoqProject.                   *)
(* Custodian. wall9 landing line.                                       *)
(* Build. coqc 9.3.0 with -native-compiler no -q and the             *)
(*   -Q tree mapping; rc=0 gate, vo magic 436f7121 000160bc,         *)
(*   .vo newer than source (comment-only edits since build).         *)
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

Local Open Scope Q_scope.

Lemma outer_hl_bridge : forall m : nat,
  hl_lcm_upto m = N.to_nat (lcm_upto (N.of_nat m)).
Proof.
  intro m.
  assert (H : N.of_nat (hl_lcm_upto m) = lcm_nat m).
  { induction m as [| k IH].
    - reflexivity.
    - cbn [hl_lcm_upto lcm_nat] in *.
      rewrite outer_nat_lcm_transfer by lia.
      rewrite IH. reflexivity. }
  apply Nat2N.inj.
  rewrite N2Nat.id.
  unfold lcm_upto.
  rewrite Nat2N.id.
  exact H.
Qed.

Lemma outer_lcm_upto_succ : forall m : N,
  lcm_upto (N.succ m) = N.lcm (lcm_upto m) (N.succ m)%N.
Proof.
  intros m. unfold lcm_upto.
  rewrite N2Nat.inj_succ, lcm_nat_S, Nat2N.inj_succ.
  f_equal. rewrite N2Nat.id. reflexivity.
Qed.

Lemma outer_coprime_split_or_ppow : forall y : N, (2 <= y)%N ->
  (exists a b : N, (2 <= a)%N /\ (2 <= b)%N /\ y = (a * b)%N /\ N.gcd a b = 1%N) \/
  (exists p e : N, cp89c_primespec p /\ (1 <= e)%N /\ y = N.pow p e).
Proof.
  intros y Hy2.
  assert (Hgen : forall t : nat, forall y : N, (y <= N.of_nat t)%N -> (2 <= y)%N ->
    (exists a b : N, (2 <= a)%N /\ (2 <= b)%N /\ y = (a * b)%N /\ N.gcd a b = 1%N) \/
    (exists p e : N, cp89c_primespec p /\ (1 <= e)%N /\ y = N.pow p e)).
  { induction t as [| t IH]; intros tv Htv Htv2.
    - cbn in Htv. exfalso. lia.
    - destruct (cp89c_prime_divisor tv Htv2) as [q [Hq2 Hqd]].
      destruct (N.eq_dec q tv) as [Eqy | NEqy].
      + right. exists q, 1%N. split; [exact Hq2 |]. split; [lia |].
        rewrite Eqy, N.pow_1_r. reflexivity.
      + destruct Hqd as [u Hu].
        assert (Hu2 : (2 <= u)%N).
        { destruct (N.eq_dec u 0%N) as [Eu0 | Eu0].
          - rewrite Eu0, N.mul_0_l in Hu. rewrite Hu in Htv2. lia.
          - destruct (N.eq_dec u 1%N) as [Eu1 | Eu1].
            + rewrite Eu1, N.mul_1_l in Hu. exfalso. apply NEqy.
              rewrite Hu. reflexivity.
            + lia. }
        assert (Hult : (u < tv)%N) by (rewrite Hu; apply cp89n_lt_mul; [lia | destruct Hq2 as [Hq2a _]; lia]).
        assert (Hut : (u <= N.of_nat t)%N) by lia.
        destruct (IH u Hut Hu2) as
          [[a [b [Ha [Hb [Hub Hgab]]]]] | [w [f [Hw [Hf1 Huw]]]]].
        * destruct (N.eq_dec (N.gcd q b) 1%N) as [Hgb1 | HgbN].
          -- left. exists ((q * a)%N), b.
             split; [ apply (N.le_trans 2%N (2 * 2)%N);
                      [lia | apply N.mul_le_mono; [apply (proj1 Hq2) | lia]] |].
             split; [exact Hb |]. split.
             ++ rewrite Hu, Hub. ring.
             ++ apply outer_gcd_mul_dvd_1; [exact Hgb1 | exact Hgab].
          -- assert (Hqb : (q | b)%N).
             { assert (Hgg : N.gcd q b = q%N).
               { destruct (cp89n_divisor_of_prime q (N.gcd q b) Hq2
                            (N.gcd_divide_l q b)) as [Hg1 | Hgq].
               - exfalso. rewrite Hg1 in HgbN. lia.
               - exact (eq_sym Hgq). }
               rewrite <- Hgg. apply N.gcd_divide_r. }
             assert (Hga1 : N.gcd q a = 1%N).
             { destruct (cp89n_divisor_of_prime q (N.gcd q a) Hq2
                          (N.gcd_divide_l q a)) as [Hg1 | Hgq].
               - exact Hg1.
               - exfalso.
                 assert (Hqa : (q | a)%N).
                 { apply (N.divide_trans q (N.gcd q a) a).
                   ++ rewrite <- Hgq. apply N.divide_refl.
                   ++ apply N.gcd_divide_r. }
                 assert (Hqg : (q | N.gcd a b)%N)
                   by (apply N.gcd_greatest; assumption).
                 rewrite Hgab in Hqg.
                 pose proof (N.divide_1_r q Hqg) as Hq1.
                 rewrite Hq1 in Hq2. lia. }
             left. exists ((q * b)%N), a.
             split; [ apply (N.le_trans 2%N (2 * 2)%N);
                      [lia | apply N.mul_le_mono; [apply (proj1 Hq2) | lia]] |].
             split; [exact Ha |]. split.
             ++ rewrite Hu, Hub. ring.
             ++ apply outer_gcd_mul_dvd_1;
                [exact Hga1 | apply outer_gcd_comm_1; exact Hgab].
        * destruct (N.eq_dec q w) as [Eqw | NEqw].
          -- right. exists q, (N.succ f).
             split; [exact Hq2 |]. split; [lia |].
             rewrite Hu, Huw, <- Eqw, cp89c_pow_succ. ring.
          -- left. exists q, (N.pow w f).
             split; [exact (proj1 Hq2) |].
             split.
             ++ apply (N.le_trans 2%N w); [apply (proj1 Hw) |].
                apply (N.le_trans w (N.pow w 1%N)).
                ** rewrite N.pow_1_r. apply N.le_refl.
                ** apply N.pow_le_mono_r; [pose proof (proj1 Hw) as Hwpos; lia | lia].
             ++ split.
                ** rewrite Hu, Huw. ring.
                ** destruct (N.eq_dec (N.gcd q (N.pow w f)) 1%N)
                     as [Hg1 | HgN].
                   --- exact Hg1.
                   --- exfalso.
                       assert (Hgq : N.gcd q (N.pow w f) = q%N).
                       { destruct (cp89n_divisor_of_prime q
                                     (N.gcd q (N.pow w f)) Hq2
                                     (N.gcd_divide_l q (N.pow w f)))
                            as [Hgg1 | Hggq].
                         - exfalso. rewrite Hgg1 in HgN. lia.
                         - exact (eq_sym Hggq). }
                       assert (Hqwf : (q | N.pow w f)%N).
                       { apply (N.divide_trans q (N.gcd q (N.pow w f))
                                  (N.pow w f)).
                         - rewrite Hgq. apply N.divide_refl.
                         - apply N.gcd_divide_r. }
                       pose proof (cp89c_ppow_prime_eq w f q Hw Hq2 Hf1 Hqwf)
                         as Hqw.
                       rewrite Hqw in NEqw. exfalso. apply NEqw.
                       reflexivity. }
  exact (Hgen (N.to_nat y) y
           ltac:(rewrite N2Nat.id; apply N.le_refl) Hy2).
Qed.
Lemma outer_lcm_jump : forall m : N,
  (lcm_upto (N.succ m) = lcm_upto m) \/
  (exists p e : N, cp89c_primespec p /\ (1 <= e)%N /\ N.succ m = N.pow p e /\
    (lcm_upto (N.succ m) <= lcm_upto m * p)%N).
Proof.
  intros m.
  destruct (N.eq_dec m 0%N) as [Ez | Ez].
  - left. rewrite Ez. reflexivity.
  - assert (Hm1 : (1 <= m)%N) by lia.
    destruct (outer_coprime_split_or_ppow (N.succ m) ltac:(lia)) as
      [[a [b [Ha [Hb [Hmul Hgab]]]]] | [p [e [Hp [He1 Hpow]]]]].
    + left. rewrite outer_lcm_upto_succ. apply outer_lcm_simplify.
      * assert (Ham : (a <= m)%N).
        { assert (Halt : (a < N.succ m)%N).
          { rewrite Hmul. apply cp89n_lt_mul; lia. }
          lia. }
        assert (Hbm : (b <= m)%N).
        { assert (Hblt : (b < N.succ m)%N).
          { rewrite Hmul, (N.mul_comm a b). apply cp89n_lt_mul; lia. }
          lia. }
        assert (Habm : (N.succ m | lcm_upto m)%N).
        { rewrite Hmul.
          destruct (divide_lcm_upto m a ltac:(lia) Ham) as [s Hs].
          destruct (divide_lcm_upto m b ltac:(lia) Hbm) as [t Ht].
          assert (Hbs : (b | s)%N).
          { apply (N.gauss b a s).
            - exists t. rewrite <- Ht, (N.mul_comm a s), <- Hs. reflexivity.
            - apply outer_gcd_comm_1. exact Hgab. }
          destruct Hbs as [u Hu].
          exists u. rewrite (N.mul_comm a b), N.mul_assoc, <- Hu, <- Hs. reflexivity. }
        exact Habm.
      * apply cp89f_lcm_upto_ge1.
    + right. exists p, e. split; [exact Hp |]. split; [exact He1 |].
      split; [exact Hpow |].
      assert (Hef : e = N.succ (N.pred e)) by (symmetry; apply N.succ_pred; lia).
      assert (Hp0 : p <> 0%N) by (pose proof (proj1 Hp); lia).
      assert (Hpe : (N.pow p e = p * N.pow p (N.pred e))%N).
      { rewrite Hef at 1. apply cp89c_pow_succ. }
      assert (Hxp1 : (N.pow p (N.pred e) | lcm_upto m)%N).
      { apply divide_lcm_upto.
        - pose proof (N.pow_nonzero p (N.pred e) Hp0) as Hnz. lia.
        - apply (proj1 (N.lt_succ_r (N.pow p (N.pred e)) m)).
          rewrite Hpow. rewrite Hpe.
          rewrite (N.mul_comm p (N.pow p (N.pred e))).
          apply cp89n_lt_mul.
          ++ pose proof (N.pow_nonzero p (N.pred e) Hp0). lia.
          ++ pose proof (proj1 Hp) as Hp2. lia. }
      assert (Hpep : (N.pow p e | lcm_upto m * p)%N).
      { destruct Hxp1 as [w Hw].
        exists w.
        rewrite Hw, Hpe. ring. }
      apply outer_divide_le.
      * rewrite outer_lcm_upto_succ, Hpow.
        apply N.lcm_least.
        { exists p. ring. }
        { exact Hpep. }
      * pose proof (proj1 Hp) as Hp2.
        apply (N.mul_le_mono 1%N (lcm_upto m) 1%N p).
        { apply cp89f_lcm_upto_ge1. }
        { lia. }
Qed.

(* ==================== Section 5. The pure-N fold (G5-1) ==================== *)

Lemma outer_ppow_cap_N : forall p : N, cp89c_primespec p ->
  (N.pow p outer_B <= N.pow 2%N (Z.to_N (outer_capB outer_B (Z.of_N p))))%N.
Proof.
  intros p Hp. destruct Hp as [Hp2 _].
  assert (Hp2Z : (2 <= Z.of_N p)%Z)
    by (apply (proj1 (N2Z.inj_le 2%N p)); exact Hp2).
  pose proof (outer_ppow_cap outer_B (Z.of_N p) ltac:(unfold outer_B; lia) Hp2Z)
    as HZ.
  apply (proj2 (N2Z.inj_le (N.pow p outer_B)
                  (N.pow 2%N (Z.to_N (outer_capB outer_B (Z.of_N p)))))).
  rewrite N2Z.inj_pow. rewrite N2Z.inj_pow.
  change (Z.of_N 2%N) with 2%Z.
  rewrite (outer_ZofN_ZtoN (outer_capB outer_B (Z.of_N p))
             (outer_capB_ge0 (Z.of_N p))).
  exact (proj1 (Z.leb_le _ _) (eq_of_id HZ)).
Qed.
