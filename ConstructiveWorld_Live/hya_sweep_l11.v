(* Mission. hya_sweep_l11 module (pi-norm second-phase return, batch SETCI-RSI-W2-001).
   Dependencies. the standard library.
   References. pi-norm second-phase return set (batch SETCI-RSI-W2-001).
   Constructivity. scan-clean: admission-free and postulate-free.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)

(* Provenance block: *)
(* hya_sweep_l11.v - run wave-red32-024, slice l11.                                *)
(* v11 isomorphism sweep: the 8n+3 coefficient channel, classes n mod 121.         *)
(*                                                                                 *)
(* Program face anchor: the Hesc limb-2 linear form A(n)*q + B(n)*p carried at     *)
(* ConstructiveWorld_Live/piu_zz_e_carrier.v:655-664, with the A/B channel faces   *)
(* at ConstructiveWorld_Live/planb4_g1_ab_def.v:60-74. This file proves the        *)
(* 11-valuation class-constancy facts for one same-shape audit channel (8n+3).     *)
(*                                                                                 *)
(* E-a honest anchor: nothing here says anything about pi normality. Bailey-       *)
(* Crandall stays the level-5 wall; a clean valuation spectrum is not regularity.  *)
(* Liberation-state labels: every theorem below is unconditional (hypotheses are   *)
(* explicit forall arguments, no Section Hypothesis carrier). The reading of the   *)
(* sweep as program-face evidence for the nonvanishing linear-form family is       *)
(* open-problem-layer bookkeeping and is kept out of the statements.                 *)
(* Eight-zero: admission-free and postulate-free, zero skip.                 *)
(* Integer arithmetic only: no floating point. The battery is three independent    *)
(* vm_compute shots that must agree, backed by three negative controls.            *)
(* Fail-loud shape: v11 returns None on zero argument or exhausted fuel; the       *)
(* sentinel 999 in optv marks None and the battery asserts it never appears.       *)

From Stdlib Require Import List ZArith Lia.
Import ListNotations.
Open Scope Z_scope.

(* ================================================================= *)
(* 1. The valuation, fuel-carried, fail-loud via option.             *)
(* ================================================================= *)

Fixpoint v11 (fuel : nat) (n : Z) : option nat :=
  match fuel with
  | O => None
  | S f => if Z.eqb n 0 then None
           else if Z.eqb (n mod 11) 0
                then match v11 f (n / 11) with
                     | Some k => Some (S k)
                     | None => None
                     end
                else Some 0%nat
  end.

Lemma v11_S : forall f : nat, forall n : Z, v11 (S f) n =
  if Z.eqb n 0 then None
  else if Z.eqb (n mod 11) 0
       then match v11 f (n / 11) with
            | Some k => Some (S k)
            | None => None
            end
       else Some 0%nat.
Proof. reflexivity. Qed.

(* --- small divide helpers, written manually against checked signatures --- *)

Lemma dv_exists : forall d n : Z, (d | n) -> exists w : Z, n = w * d.
Proof. intros d n H. destruct H as [w Hw]. exists w. exact Hw. Qed.

Lemma dv_intro : forall d n w : Z, n = w * d -> (d | n).
Proof. intros d n w H. exists w. exact H. Qed.

Lemma div_exact_pos : forall d n w : Z, 0 < d -> n = d * w -> n / d = w.
Proof.
  intros d n w Hd Heq. symmetry. apply (Z.div_unique n d w 0).
  left. lia. lia.
Qed.

Lemma mod0_div : forall d n : Z, 0 < d -> n mod d = 0 <-> (d | n).
Proof.
  intros d n Hd. split.
  - intro Hm. apply (dv_intro d n (n / d)).
    pose proof (Z.div_mod n d ltac:(lia)) as Hq. lia.
  - intro Hdvn. destruct (dv_exists _ _ Hdvn) as [w Hw].
    rewrite Hw. apply Z.mod_mul. lia.
Qed.

Lemma div11_mul : forall w : Z, (11 * w) / 11 = w.
Proof. intros w. apply div_exact_pos; [lia | reflexivity]. Qed.

Lemma mod11_mul : forall w : Z, (11 * w) mod 11 = 0.
Proof.
  intros w. pose proof (Z.div_mod (11 * w) 11 ltac:(lia)) as Hq.
  rewrite div11_mul in Hq. lia.
Qed.

Lemma div121_mul : forall w : Z, (121 * w) / 121 = w.
Proof. intros w. apply div_exact_pos; [lia | reflexivity]. Qed.

Lemma mod121_mul : forall w : Z, (121 * w) mod 121 = 0.
Proof.
  intros w. pose proof (Z.div_mod (121 * w) 121 ltac:(lia)) as Hq.
  rewrite div121_mul in Hq. lia.
Qed.

Lemma div121_8 : forall d : Z, (121 | 8 * d) -> (121 | d).
Proof.
  intros d H. destruct (dv_exists _ _ H) as [w Hw].
  apply (dv_intro 121 d (106 * w - 7 * d)).
  assert (H848 : 848 * d = 121 * (106 * w)).
  { replace (848 * d) with (106 * (8 * d)) by ring. rewrite Hw. ring. }
  assert (H847 : 847 * d = 121 * (7 * d)).
  { replace (847 * d) with (7 * (121 * d)) by ring. ring. }
  assert (Hgoal : 848 * d - 847 * d = (106 * w - 7 * d) * 121).
  { rewrite H848, H847. ring. }
  exact (eq_trans (ltac:(ring) : d = 848 * d - 847 * d) Hgoal).
Qed.

Lemma pow11_succ : forall j : nat, 11 ^ Z.of_nat (S j) = 11 * 11 ^ Z.of_nat j.
Proof. intros j. rewrite Nat2Z.inj_succ. apply Z.pow_succ_r. lia. Qed.

Lemma pow11_0 : 11 ^ Z.of_nat 0 = 1.
Proof. vm_compute. reflexivity. Qed.

Lemma pow11_1 : 11 ^ Z.of_nat 1 = 11.
Proof. vm_compute. reflexivity. Qed.

Lemma pow11_2 : 11 ^ Z.of_nat 2 = 121.
Proof. vm_compute. reflexivity. Qed.

Lemma pow11_pos : forall k : nat, 0 < 11 ^ Z.of_nat k.
Proof.
  induction k as [|k IH].
  - rewrite pow11_0. lia.
  - rewrite pow11_succ. lia.
Qed.

Lemma pow11_div_le : forall m k : nat, (m <= k)%nat ->
  forall M : Z, (11 ^ Z.of_nat k | M) -> (11 ^ Z.of_nat m | M).
Proof.
  intros m k Hmk M Hd. destruct (dv_exists _ _ Hd) as [w Hw].
  apply (dv_intro (11 ^ Z.of_nat m) M (11 ^ Z.of_nat (k - m) * w)).
  rewrite Hw.
  replace (Z.of_nat k) with (Z.of_nat m + Z.of_nat (k - m)) at 1 by lia.
  rewrite Z.pow_add_r by lia. ring.
Qed.

(* ================================================================= *)
(* 2. Soundness and completeness of the fuel-carried valuation.      *)
(*    [unconditional]                                                *)
(* ================================================================= *)

Lemma v11_sound : forall f : nat, forall n : Z, forall k : nat,
  v11 f n = Some k -> (11 ^ Z.of_nat k | n) /\ ~ (11 ^ Z.of_nat (S k) | n).
Proof.
  induction f as [|f IH]; intros n k H; [discriminate H|].
  rewrite v11_S in H.
  destruct (Z.eqb n 0) eqn:H0.
  - discriminate H.
  - try rewrite H0 in H.
    apply Z.eqb_neq in H0.
    destruct (Z.eqb (n mod 11) 0) eqn:Hm.
    + try rewrite Hm in H.
      apply Z.eqb_eq in Hm.
      destruct (v11 f (n / 11)) as [j|] eqn:Hrec.
      * try rewrite Hrec in H.
        injection H as Hk. subst k.
        destruct (IH (n / 11) j Hrec) as [Hd1 Hd2].
        assert (Hn11 : n = 11 * (n / 11))
          by (pose proof (Z.div_mod n 11 ltac:(lia)) as Hq; lia).
        split.
        -- destruct (dv_exists _ _ Hd1) as [w Hw].
           apply (dv_intro (11 ^ Z.of_nat (S j)) n w).
           rewrite Hn11, Hw, pow11_succ. ring.
        -- intro Hbad. destruct (dv_exists _ _ Hbad) as [w' Hw'].
           rewrite pow11_succ in Hw'.
           assert (Hq' : n / 11 = 11 ^ Z.of_nat (S j) * w')
             by (apply div_exact_pos; [lia | rewrite Hw'; ring]).
           apply Hd2. apply (dv_intro (11 ^ Z.of_nat (S j)) (n / 11) w').
           rewrite Hq'. ring.
      * try rewrite Hrec in H. discriminate H.
    + try rewrite Hm in H.
      apply Z.eqb_neq in Hm.
      injection H as Hk. subst k.
      split.
      * apply (dv_intro (11 ^ Z.of_nat 0) n n). rewrite pow11_0. ring.
      * rewrite pow11_1. intro Hd11.
        assert (Hm' : n mod 11 = 0)
          by (apply (proj2 (mod0_div 11 n ltac:(lia))); exact Hd11).
        lia.
Qed.

Lemma v11_complete : forall f : nat, forall n : Z, forall k : nat,
  n <> 0 -> (11 ^ Z.of_nat k | n) -> ~ (11 ^ Z.of_nat (S k) | n) ->
  (k < f)%nat -> v11 f n = Some k.
Proof.
  induction f as [|f IH]; intros n k Hn Hd Hnd Hf; [lia|].
  rewrite v11_S.
  assert (Hb0 : Z.eqb n 0 = false) by (apply Z.eqb_neq; exact Hn).
  rewrite Hb0.
  destruct k as [|j].
  - destruct (Z.eqb (n mod 11) 0) eqn:Hm.
    + apply Z.eqb_eq in Hm. apply (proj1 (mod0_div 11 n ltac:(lia))) in Hm.
      rewrite pow11_1 in Hnd. exfalso. exact (Hnd Hm).
    + reflexivity.
  - assert (Hm0 : Z.eqb (n mod 11) 0 = true).
    { apply Z.eqb_eq. apply (proj2 (mod0_div 11 n ltac:(lia))).
      destruct (dv_exists _ _ Hd) as [w Hw].
      rewrite pow11_succ in Hw.
      apply (dv_intro 11 n (w * 11 ^ Z.of_nat j)).
      rewrite Hw. ring. }
    rewrite Hm0.
    assert (Hq11 : n = 11 * (n / 11))
      by (pose proof (Z.div_mod n 11 ltac:(lia)) as Hq; lia).
    assert (Hne0 : n / 11 <> 0) by lia.
    destruct (dv_exists _ _ Hd) as [w Hw].
    rewrite pow11_succ in Hw.
    assert (Hd1 : (11 ^ Z.of_nat j | n / 11)).
    { apply (dv_intro (11 ^ Z.of_nat j) (n / 11) w).
      apply (div_exact_pos 11 n (w * 11 ^ Z.of_nat j)).
      - lia.
      - rewrite Hw. ring. }
    assert (Hd2 : ~ (11 ^ Z.of_nat (S j) | n / 11)).
    { intro Hbad. destruct (dv_exists _ _ Hbad) as [w' Hw'].
      apply Hnd. apply (dv_intro (11 ^ Z.of_nat (S (S j))) n w').
      rewrite Hq11, Hw', (pow11_succ (S j)). ring. }
    rewrite (IH (n / 11) j Hne0 Hd1 Hd2 ltac:(lia)).
    reflexivity.
Qed.

(* ================================================================= *)
(* 3. Fuel sufficiency inside the battery window |n| < 1331 = 11^3.  *)
(*    [unconditional]                                                *)
(* ================================================================= *)

Lemma v11_7_class : forall n : Z, n <> 0 -> Z.abs n < 1331 ->
  v11 7 n = if Z.eqb (n mod 121) 0 then Some 2%nat
            else if Z.eqb (n mod 11) 0 then Some 1%nat
            else Some 0%nat.
Proof.
  intros n Hn Hb.
  assert (Hb0 : Z.eqb n 0 = false) by (apply Z.eqb_neq; exact Hn).
  rewrite v11_S, Hb0.
  pose proof (Z.div_mod n 11 ltac:(lia)) as Hq11.
  pose proof (Z.div_mod (n / 11) 11 ltac:(lia)) as Hq2.
  destruct (Z.eqb (n mod 11) 0) eqn:Hm11.
  - apply Z.eqb_eq in Hm11.
    assert (Hn11 : n = 11 * (n / 11)) by lia.
    assert (Hne0 : n / 11 <> 0) by lia.
    rewrite v11_S, (proj2 (Z.eqb_neq _ _) Hne0).
    destruct (Z.eqb ((n / 11) mod 11) 0) eqn:Hm2.
    + apply Z.eqb_eq in Hm2.
      assert (Hn121a : n = 121 * ((n / 11) / 11)) by lia.
      assert (Hbridge : (n / 11) / 11 = n / 121)
        by (symmetry; apply div_exact_pos; [lia | exact Hn121a]).
      rewrite Hbridge in Hq2.
      assert (Hq121 : n / 11 = 11 * (n / 121)) by lia.
      assert (Hn121 : n = 121 * (n / 121)) by lia.
      assert (Hz0 : n / 121 <> 0) by lia.
      assert (Hab : Z.abs (n / 121) < 11).
      { assert (Hmul : Z.abs (121 * (n / 121)) = 121 * Z.abs (n / 121))
          by apply Z.abs_mul.
        assert (Habsn : Z.abs n = Z.abs (121 * (n / 121)))
          by (f_equal; exact Hn121).
        lia. }
      assert (Hm3 : Z.eqb ((n / 121) mod 11) 0 = false).
      { apply Z.eqb_neq. intro Hc.
        assert (Hd : (11 | n / 121))
          by (apply (proj1 (mod0_div 11 (n / 121) ltac:(lia))); exact Hc).
        destruct (dv_exists _ _ Hd) as [z Hz].
        assert (Hzne : z <> 0) by lia.
        assert (Habsz : 0 < Z.abs z) by (apply Z.abs_pos; exact Hzne).
        assert (Z.abs (n / 121) = 11 * Z.abs z)
          by (rewrite Hz, Z.abs_mul; change (Z.abs 11) with 11; ring).
        lia. }
      rewrite <- Hbridge in Hz0, Hm3.
      assert (H121 : Z.eqb (n mod 121) 0 = true).
      { apply Z.eqb_eq. rewrite Hn121. apply mod121_mul. }
      rewrite H121.
      rewrite v11_S.
      rewrite (proj2 (Z.eqb_neq _ _) Hz0), Hm3.
      reflexivity.
    + apply Z.eqb_neq in Hm2.
      assert (Hne121 : n mod 121 <> 0).
      { intro Hc.
        assert (Hd : (121 | n))
          by (apply (proj1 (mod0_div 121 n ltac:(lia))); exact Hc).
        destruct (dv_exists _ _ Hd) as [w Hw].
        assert (Hq' : n / 11 = 11 * w) by lia.
        assert ((n / 11) mod 11 = 0) by (rewrite Hq'; apply mod11_mul).
        lia. }
      rewrite (proj2 (Z.eqb_neq _ _) Hne121).
      reflexivity.
  - apply Z.eqb_neq in Hm11.
    assert (Hne121 : n mod 121 <> 0).
    { intro Hc.
      assert (Hd : (121 | n))
        by (apply (proj1 (mod0_div 121 n ltac:(lia))); exact Hc).
      assert (Hd11 : (11 | n)).
      { apply Z.divide_trans with (m := 121).
        - apply (dv_intro 11 121 11). ring.
        - exact Hd. }
      apply (proj2 (mod0_div 11 n ltac:(lia))) in Hd11. lia. }
    rewrite (proj2 (Z.eqb_neq _ _) Hne121).
    reflexivity.
Qed.

(* ================================================================= *)
(* 4. Ultrametric step: the strictly smaller valuation decides the   *)
(*    difference. [unconditional]                                    *)
(* ================================================================= *)

Lemma v11_diff_lt : forall f : nat, forall x y : Z, forall vx vy : nat,
  v11 f x = Some vx -> v11 f y = Some vy -> (vx < vy)%nat -> (vx < f)%nat ->
  v11 f (x - y) = Some vx.
Proof.
  intros f x y vx vy Hx Hy Hlt Hf.
  destruct (v11_sound f x vx Hx) as [Hd1 Hd2].
  destruct (v11_sound f y vy Hy) as [Hd3 _].
  assert (Hp2 : (11 ^ Z.of_nat (S vx) | y)).
  { apply (pow11_div_le (S vx) vy); [lia | exact Hd3]. }
  destruct (dv_exists _ _ Hd1) as [a Ha].
  destruct (dv_exists _ _ Hp2) as [b Hb].
  assert (HDpos : 0 < 11 ^ Z.of_nat vx) by apply pow11_pos.
  assert (HbD : y = 11 ^ Z.of_nat vx * (11 * b)).
  { rewrite Hb, pow11_succ. ring. }
  assert (Hsplit : x - y = 11 ^ Z.of_nat vx * (a - 11 * b)).
  { rewrite Ha, HbD. ring. }
  assert (Hna : ~ (11 | a)).
  { intro Hc. destruct (dv_exists _ _ Hc) as [w4 Hw4].
    apply Hd2. rewrite pow11_succ.
    apply (dv_intro (11 * 11 ^ Z.of_nat vx) x w4).
    rewrite Ha, Hw4. ring. }
  assert (Hnc : ~ (11 | a - 11 * b)).
  { intro Hc. destruct (dv_exists _ _ Hc) as [w5 Hw5].
    apply Hna.
    apply (dv_intro 11 a (w5 + b)).
    replace a with (a - 11 * b + 11 * b) by ring.
    rewrite Hw5. ring. }
  assert (Hdxy : (11 ^ Z.of_nat vx | x - y)).
  { rewrite Hsplit. apply (dv_intro _ _ (a - 11 * b)). ring. }
  assert (Hndxy : ~ (11 ^ Z.of_nat (S vx) | x - y)).
  { rewrite pow11_succ. intro Hbad.
    destruct (dv_exists _ _ Hbad) as [w6 Hw6].
    assert (Hcancel : a - 11 * b = w6 * 11).
    { apply (proj1 (Z.mul_cancel_l (a - 11 * b) (w6 * 11)
                      (11 ^ Z.of_nat vx) ltac:(lia))).
      rewrite <- Hsplit, Hw6. ring. }
    exact (Hnc (dv_intro 11 (a - 11 * b) w6 Hcancel)). }
  assert (Hne : x - y <> 0).
  { intro Hc. apply Hndxy.
    apply (dv_intro (11 ^ Z.of_nat (S vx)) (x - y) 0). lia. }
  apply (v11_complete f (x - y) vx Hne Hdxy Hndxy). exact Hf.
Qed.

(* ================================================================= *)
(* 5. Class constancy and the ultrametric closed form.               *)
(*    [unconditional]                                                *)
(* ================================================================= *)

Theorem class_constancy : forall n n0 : Z,
  (n - n0) mod 121 = 0 -> (8 * n0 + 3) mod 121 <> 0 ->
  Z.abs (8 * n + 3) < 1331 -> Z.abs (8 * n0 + 3) < 1331 ->
  v11 7 (8 * n + 3) = v11 7 (8 * n0 + 3).
Proof.
  intros n n0 Hmod Hn0flat Hbx Hby.
  assert (Hxy : 8 * n + 3 - (8 * n0 + 3) = 8 * (n - n0)) by ring.
  assert (Hd121 : (121 | n - n0))
    by (apply (proj1 (mod0_div 121 (n - n0) ltac:(lia))); exact Hmod).
  assert (Hd8 : (121 | 8 * (n - n0))).
  { destruct (dv_exists _ _ Hd121) as [w Hw].
    apply (dv_intro 121 (8 * (n - n0)) (8 * w)). rewrite Hw. ring. }
  assert (H121xy : (121 | (8 * n + 3) - (8 * n0 + 3))).
  { rewrite Hxy. exact Hd8. }
  assert (H121rev : (121 | (8 * n0 + 3) - (8 * n + 3))).
  { destruct H121xy as [w Hw]. apply (dv_intro 121 _ (- w)).
    replace ((8 * n0 + 3) - (8 * n + 3))
      with (-(8 * n + 3 - (8 * n0 + 3))) by ring.
    rewrite Hw. ring. }
  assert (Hdiv11 : (11 | 121)) by (apply (dv_intro 11 121 11); ring).
  assert (Hy0 : (8 * n0 + 3) <> 0).
  { intro Hc. apply Hn0flat. rewrite Hc. vm_compute. reflexivity. }
  assert (Hx0 : (8 * n + 3) <> 0).
  { intro Hc.
    pose proof (div121_8 (n - n0) Hd8) as Hd.
    rewrite Hc in Hxy.
    destruct (dv_exists _ _ Hd) as [w Hw].
    assert (Hneg : (8 * n0 + 3) = -(8 * (n - n0))) by lia.
    rewrite Hw in Hneg.
    apply Hn0flat.
    apply (proj2 (mod0_div 121 (8 * n0 + 3) ltac:(lia))).
    apply (dv_intro 121 (8 * n0 + 3) (-8 * w)). lia. }
  pose proof (v11_7_class (8 * n0 + 3) Hy0 Hby) as Hcy.
  pose proof (v11_7_class (8 * n + 3) Hx0 Hbx) as Hcx.
  assert (Hclassy : v11 7 (8 * n0 + 3) = Some 0%nat \/ v11 7 (8 * n0 + 3) = Some 1%nat).
  { destruct (Z.eqb ((8 * n0 + 3) mod 121) 0) eqn:E1.
    - apply Z.eqb_eq in E1. exact (False_ind _ (Hn0flat E1)).
    - destruct (Z.eqb ((8 * n0 + 3) mod 11) 0) eqn:E2.
      + rewrite Hcy. exact (or_intror eq_refl).
      + rewrite Hcy. exact (or_introl eq_refl). }
  assert (Hclassx : v11 7 (8 * n + 3) = Some 0%nat \/
                    v11 7 (8 * n + 3) = Some 1%nat \/
                    v11 7 (8 * n + 3) = Some 2%nat).
  { destruct (Z.eqb ((8 * n + 3) mod 121) 0) eqn:E1.
    - apply Z.eqb_eq in E1.
      assert (Hyflat : (8 * n0 + 3) mod 121 = 0).
      { apply (proj2 (mod0_div 121 (8 * n0 + 3) ltac:(lia))).
        destruct (dv_exists _ _ Hd8) as [w2 Hw2].
        destruct (dv_exists _ _ (proj1 (mod0_div 121 (8 * n + 3)
                     ltac:(lia)) E1)) as [w1 Hw1].
        apply (dv_intro 121 (8 * n0 + 3) (w1 - w2)).
        replace (8 * n0 + 3) with ((8 * n + 3) - (8 * (n - n0)))
          by ring.
        rewrite Hw1, Hw2. ring. }
      exact (False_ind _ (Hn0flat Hyflat)).
    - destruct (Z.eqb ((8 * n + 3) mod 11) 0) eqn:E2.
      + rewrite Hcx. exact (or_intror (or_introl eq_refl)).
      + rewrite Hcx. exact (or_introl eq_refl). }
  destruct Hclassy as [Hyv | Hyv]; destruct Hclassx as [Hxv | [Hxv | Hxv]].
  - rewrite Hxv, Hyv. reflexivity.
  - exfalso.
    pose proof (v11_diff_lt 7 (8 * n0 + 3) (8 * n + 3) 0 1
                  Hyv Hxv ltac:(lia) ltac:(lia)) as Hdiff.
    destruct (v11_sound 7 ((8 * n0 + 3) - (8 * n + 3)) 0 Hdiff) as [_ Hns].
    rewrite pow11_1 in Hns.
    assert (H11 : (11 | (8 * n0 + 3) - (8 * n + 3))).
    { apply Z.divide_trans with (m := 121). exact Hdiv11. exact H121rev. }
    exact (Hns H11).
  - exfalso.
    pose proof (v11_diff_lt 7 (8 * n0 + 3) (8 * n + 3) 0 2
                  Hyv Hxv ltac:(lia) ltac:(lia)) as Hdiff.
    destruct (v11_sound 7 ((8 * n0 + 3) - (8 * n + 3)) 0 Hdiff) as [_ Hns].
    rewrite pow11_1 in Hns.
    assert (H11 : (11 | (8 * n0 + 3) - (8 * n + 3))).
    { apply Z.divide_trans with (m := 121). exact Hdiv11. exact H121rev. }
    exact (Hns H11).
  - exfalso.
    pose proof (v11_diff_lt 7 (8 * n + 3) (8 * n0 + 3) 0 1
                  Hxv Hyv ltac:(lia) ltac:(lia)) as Hdiff.
    destruct (v11_sound 7 ((8 * n + 3) - (8 * n0 + 3)) 0 Hdiff) as [_ Hns].
    rewrite pow11_1 in Hns.
    assert (H11 : (11 | (8 * n + 3) - (8 * n0 + 3))).
    { apply Z.divide_trans with (m := 121). exact Hdiv11. exact H121xy. }
    exact (Hns H11).
  - rewrite Hxv, Hyv. reflexivity.
  - exfalso.
    pose proof (v11_diff_lt 7 (8 * n0 + 3) (8 * n + 3) 1 2
                  Hyv Hxv ltac:(lia) ltac:(lia)) as Hdiff.
    destruct (v11_sound 7 ((8 * n0 + 3) - (8 * n + 3)) 1 Hdiff) as [_ Hns].
    rewrite pow11_2 in Hns.
    exact (Hns H121rev).
Qed.

(* the closed form: the value at n is the value at its class
   representative n mod 121, wherever the class is not flattened.      *)
(* [unconditional; the two hypotheses are load-bearing: the first is   *)
(*  the fuel window of the computational face, the second excludes the *)
(*  unique flattened class, whose necessity NC1 demonstrates]          *)

Definition linform_l11 (n : Z) : option nat := v11 7 (8 * (n mod 121) + 3).

Theorem closed_form_l11 : forall n : Z,
  Z.abs (8 * n + 3) < 1331 ->
  (8 * (n mod 121) + 3) mod 121 <> 0 ->
  v11 7 (8 * n + 3) = linform_l11 n.
Proof.
  intros n Hb Hflat. unfold linform_l11.
  apply (class_constancy n (n mod 121)).
  - rewrite Zminus_mod.
    rewrite (Z.mod_small (n mod 121) 121)
      by (pose proof (Z.mod_pos_bound n 121 ltac:(lia)); lia).
    replace (n mod 121 - n mod 121) with 0 by ring.
    vm_compute. reflexivity.
  - intro Hc. apply Hflat. rewrite Hc. vm_compute. reflexivity.
  - exact Hb.
  - pose proof (Z.mod_pos_bound n 121 ltac:(lia)) as Hrb. lia.
Qed.

(* ================================================================= *)
(* 6. The flattened class: honestly registered, not forced.          *)
(*    [unconditional]                                                *)
(* ================================================================= *)

Theorem flat_class_45 : (8 * 45 + 3) mod 121 = 0.
Proof. vm_compute. reflexivity. Qed.

Theorem flat_unique : forall r : Z, (8 * r + 3) mod 121 = 0 -> r mod 121 = 45.
Proof.
  intros r H.
  assert (H45 : (8 * 45 + 3) mod 121 = 0) by (vm_compute; reflexivity).
  assert (Hd8 : (121 | 8 * (r - 45))).
  { destruct (dv_exists _ _ (proj1 (mod0_div 121 (8 * r + 3) ltac:(lia)) H))
      as [w1 Hw1].
    destruct (dv_exists _ _ (proj1 (mod0_div 121 (8 * 45 + 3) ltac:(lia)) H45))
      as [w2 Hw2].
    apply (dv_intro 121 (8 * (r - 45)) (w1 - w2)).
    assert (Hcomp : 8 * (r - 45) = (w1 - w2) * 121).
    { replace (8 * (r - 45)) with ((8 * r + 3) - (8 * 45 + 3)) by ring.
      rewrite Hw1, Hw2. ring. }
    exact Hcomp. }
  pose proof (div121_8 (r - 45) Hd8) as Hd45.
  destruct (dv_exists _ _ Hd45) as [w Hw].
  assert (Hr' : r = 45 + 121 * w) by lia.
  rewrite Hr'.
  pose proof (Z.mod_pos_bound (45 + 121 * w) 121 ltac:(lia)) as Hbd.
  pose proof (Z.div_mod (45 + 121 * w) 121 ltac:(lia)) as Hq.
  lia.
Qed.

Definition optv (m : Z) : nat :=
  match v11 7 m with Some k => k | None => 999 end.

Theorem table_classify : forall r : Z, 0 <= r < 121 ->
  optv (8 * r + 3) = if Z.eqb ((8 * r + 3) mod 121) 0 then 2%nat
                     else if Z.eqb ((8 * r + 3) mod 11) 0 then 1%nat
                     else 0%nat.
Proof.
  intros r Hr. unfold optv.
  assert (Hne : 8 * r + 3 <> 0) by lia.
  assert (Hbd : Z.abs (8 * r + 3) < 1331) by lia.
  rewrite (v11_7_class (8 * r + 3) Hne Hbd).
  destruct (Z.eqb ((8 * r + 3) mod 121) 0);
  destruct (Z.eqb ((8 * r + 3) mod 11) 0);
  reflexivity.
Qed.

(* ================================================================= *)
(* 7. The table and the three-shot battery over n in [1..121].       *)
(*    All value faces below are pure vm_compute; three independent   *)
(*    shots must agree byte for byte.                                *)
(* ================================================================= *)

Definition T : list nat :=
  map (fun r : nat => optv (8 * Z.of_nat r + 3)) (seq 0 121).
Definition B : list nat :=
  map (fun m : nat => optv (8 * Z.of_nat m + 3)) (seq 1 121).
Definition Br : list nat :=
  map (fun m : nat => optv (8 * Z.of_nat (m mod 121) + 3)) (seq 1 121).

Theorem battery_three_same : B = Br /\ B = skipn 1 T ++ [hd 999%nat T].
Proof. split; vm_compute; reflexivity. Qed.

(* prereg-pinned structure of the table *)
Example T_len : length T = 121%nat.
Proof. vm_compute. reflexivity. Qed.
Example T_sum : list_sum T = 12%nat.
Proof. vm_compute. reflexivity. Qed.
Example T_two_pos : filter (fun r : nat => Nat.eqb (nth r T 999%nat) 2) (seq 0 121) = [45%nat].
Proof. vm_compute. reflexivity. Qed.
Example T_one_pos : filter (fun r : nat => Nat.eqb (nth r T 999%nat) 1) (seq 0 121)
  = [1; 12; 23; 34; 56; 67; 78; 89; 100; 111]%nat.
Proof. vm_compute. reflexivity. Qed.
Example T_at_0 : nth 0 T 999%nat = 0%nat.
Proof. vm_compute. reflexivity. Qed.
Example T_at_1 : nth 1 T 999%nat = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example T_at_44 : nth 44 T 999%nat = 0%nat.
Proof. vm_compute. reflexivity. Qed.
Example T_at_45 : nth 45 T 999%nat = 2%nat.
Proof. vm_compute. reflexivity. Qed.
Example T_at_120 : nth 120 T 999%nat = 0%nat.
Proof. vm_compute. reflexivity. Qed.
Example B_at_45 : nth 44 B 999%nat = 2%nat.
Proof. vm_compute. reflexivity. Qed.
Example B_at_121 : nth 120 B 999%nat = 0%nat.
Proof. vm_compute. reflexivity. Qed.
Example battery_no_sentinel :
  existsb (fun v => Nat.eqb v 999) T = false /\
  existsb (fun v => Nat.eqb v 999) B = false /\
  existsb (fun v => Nat.eqb v 999) Br = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* closed-form instances: inside the window, and one out-of-window
   numeric cross-check (the out-of-window one is a computation check,
   not a theorem application: the fuel window is honest scope).       *)
Example closed_form_instance_in_window : v11 7 (8 * 160 + 3) = linform_l11 160.
Proof. vm_compute. reflexivity. Qed.
Example closed_form_instance_out_of_window : v11 7 (8 * 1500 + 3) = linform_l11 1500.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================= *)
(* 8. Negative controls (three; at least two are required).          *)
(* ================================================================= *)

(* NC1: the flattened class 45 admits no within-class constant.      *)
(* Same class mod 121, values 2 and 3 both occur: 166 = 45 + 121 and *)
(* 8*166+3 = 1331 = 11^3. This is the honest registration demanded   *)
(* by fail-loud: no constant is forced for class 45.                 *)
Example NC1_same_class : (166 - 45) mod 121 = 0.
Proof. reflexivity. Qed.
Example NC1_value_45 : v11 7 (8 * 45 + 3) = Some 2%nat.
Proof. vm_compute. reflexivity. Qed.
Example NC1_value_166 : v11 7 (8 * 166 + 3) = Some 3%nat.
Proof. vm_compute. reflexivity. Qed.
Example NC1_no_constant : v11 7 (8 * 45 + 3) <> v11 7 (8 * 166 + 3).
Proof. vm_compute. discriminate. Qed.

(* NC2: corruption detection: bumping the entry of the flattened     *)
(* class from 2 to 3 breaks the table.                               *)
Definition T_bad : list nat := firstn 45 T ++ 3%nat :: skipn 46 T.
Example NC2_corruption_detected : T_bad <> T.
Proof. intro H. vm_compute in H. discriminate H. Qed.

(* NC3: fuel honesty: exhausted fuel answers None, never a number.   *)
Example NC3_fuel_none : v11 2 1331 = None.
Proof. reflexivity. Qed.
Example NC3_fuel_some : v11 7 1331 = Some 3%nat.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================= *)
(* 9. Assumption closure (proof 4 of the four-proof receipt).        *)
(* ================================================================= *)

Print Assumptions v11_sound.
Print Assumptions v11_complete.
Print Assumptions v11_7_class.
Print Assumptions v11_diff_lt.
Print Assumptions class_constancy.
Print Assumptions closed_form_l11.
Print Assumptions flat_unique.
Print Assumptions table_classify.
Print Assumptions battery_three_same.
Print Assumptions NC1_no_constant.
