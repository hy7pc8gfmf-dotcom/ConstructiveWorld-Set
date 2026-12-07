(* ========================================================================= *)
(* Module   : sl4_w2_propweld                                               *)
(* Mission.  The zero-determinant weld for the SL4 witness pair: across a    *)
(*            step with vanishing determinant Delta n, the reduced          *)
(*            denominator d_n = |B n| / gcd(|A n|, |B n|) is invariant      *)
(*            while the anchor threshold 2^((5n-1)/2) grows at least 4x     *)
(*            per step.  Bare-Z tools (exact quotient, gcd positivity),     *)
(*            the bare-Z invariance, the carrier-level weld, the packaged   *)
(*            proportionality witness plus the invariance, and the          *)
(*            anchor-form carry / clear-quadruple consumption faces.        *)
(*            Decidable premises only; the forall-n nonzero account stays   *)
(*            outside, unclaimed.                                          *)
(* Dependencies. planb4_sl4_skeleton (sl4_Id, sl4_ZeqT, sl4_ZneT, sl4_ZleT, *)
(*            planb4_sl4_delta, planb4_sl4_denom_reduced);                  *)
(*            planb4_g1_ab_def (planb4_g1_A, planb4_g1_B);                  *)
(*            sl4_d5_proportional (planb4_sl4_d5_sub_eq,                    *)
(*            planb4_sl4_d5_rank1_pair); Stdlib QArith/ZArith/Lia.          *)
(* References. ZZ2020 MJCT 9 (2020) 407-419; survey volume SL4 sections     *)
(*            2/5/9; skeleton Sections 1/4/5.                              *)
(* Constructivity. every statement face is Set-carried through decidable    *)
(*            Id-of-boolean predicates (sl4_ZeqT, sl4_ZneT, sl4_ZleT, and   *)
(*            the local strict face planb4_sl4_w2_ZltT of the same family), *)
(*            sigT witnesses over Q and Set products; zero Prop statements, *)
(*            zero Prop components inside Set carriers, zero axioms, zero   *)
(*            admits; constructive Prop case analysis stays inside proof    *)
(*            bodies only; every item ends Defined, no Qed faces;           *)
(*            vm_compute confined to the concrete n = 0 ground pin.         *)
(* Build. coqc -native-compiler no -q -Q <tree root> "" sl4_w2_propweld.v  *)
(*            (Rocq 9.3.0, scripted form).                                 *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith ZArith.ZArith.
From Stdlib Require Import Lia.
Require Import planb4_sl4_skeleton.
Require Import planb4_g1_ab_def.
Require Import sl4_d5_proportional.

(* ================================================================== *)
(* Section 1. Bare-Z tools: the exact quotient and gcd positivity.    *)
(* ================================================================== *)

(* the strict Z order as a decidable Set face, the Id-of-boolean      *)
(* family of the skeleton.                                            *)
Definition planb4_sl4_w2_ZltT (a b : Z) : Set := sl4_Id (Z.ltb a b) true.

(* An exact product pins the quotient: the zero-remainder face of the *)
(* division spec.                                                     *)
Lemma planb4_sl4_w2_div_exact :
  forall g x q : Z,
    planb4_sl4_w2_ZltT 0%Z g ->
    sl4_ZeqT x (g * q)%Z ->
    sl4_ZeqT (x / g) q.
Proof.
  intros g x q Hg Hx.
  assert (Hgpos : (0 < g)%Z).
  { assert (Hb : Z.ltb 0 g = true) by (destruct Hg; reflexivity).
    exact (proj1 (Z.ltb_lt 0%Z g) Hb). }
  assert (Hxe : x = (g * q)%Z).
  { assert (Hb : Z.eqb x (g * q)%Z = true) by (destruct Hx; reflexivity).
    exact (proj1 (Z.eqb_eq x (g * q)%Z) Hb). }
  assert (Hxe2 : x = (g * q + 0)%Z) by (rewrite Hxe; ring).
  assert (Hq : q = (x / g)%Z).
  { exact (Z.div_unique x g q 0
             (or_introl (conj (Z.le_refl 0%Z) Hgpos)) Hxe2). }
  unfold sl4_ZeqT. rewrite Hq, Z.eqb_refl. apply sl4_id_refl.
Defined.

(* A gcd over absolute values is positive as soon as the row is not   *)
(* identically zero: a zero gcd divides only zero.                    *)
Lemma planb4_sl4_w2_gcd_pos_of_row_nz :
  forall x y : Z,
    sum (sl4_ZneT x 0%Z) (sl4_ZneT y 0%Z) ->
    planb4_sl4_w2_ZltT 0%Z (Z.gcd (Z.abs x) (Z.abs y)).
Proof.
  intros x y Hnz.
  assert (Hgpos : (0 < Z.gcd (Z.abs x) (Z.abs y))%Z).
  { assert (Hge : (0 <= Z.gcd (Z.abs x) (Z.abs y))%Z) by apply Z.gcd_nonneg.
    destruct (Z.eq_dec (Z.gcd (Z.abs x) (Z.abs y)) 0%Z) as [Hg0|Hgne].
    - exfalso. destruct Hnz as [Hxn|Hyn].
      + assert (Hxb : x <> 0%Z).
        { assert (Hb : Z.eqb x 0%Z = false) by (destruct Hxn; reflexivity).
          exact (proj1 (Z.eqb_neq x 0%Z) Hb). }
        destruct (Z.gcd_divide_l (Z.abs x) (Z.abs y)) as [p Hp].
        rewrite Hg0, Z.mul_0_r in Hp.
        destruct x as [|a|a]; cbn in Hp.
        * lia.
        * discriminate Hp.
        * discriminate Hp.
      + assert (Hyb : y <> 0%Z).
        { assert (Hb : Z.eqb y 0%Z = false) by (destruct Hyn; reflexivity).
          exact (proj1 (Z.eqb_neq y 0%Z) Hb). }
        destruct (Z.gcd_divide_r (Z.abs x) (Z.abs y)) as [p Hp].
        rewrite Hg0, Z.mul_0_r in Hp.
        destruct y as [|b|b]; cbn in Hp.
        * lia.
        * discriminate Hp.
        * discriminate Hp.
    - lia. }
  unfold planb4_sl4_w2_ZltT.
  rewrite (proj2 (Z.ltb_lt 0%Z (Z.gcd (Z.abs x) (Z.abs y))) Hgpos).
  apply sl4_id_refl.
Defined.

(* ================================================================== *)
(* Section 2. The bare-Z invariance: a rank-one step keeps the        *)
(*            reduced denominator |b| / gcd(|a|, |b|) unchanged.      *)
(* ================================================================== *)

Lemma planb4_sl4_w2_row_denom_stable :
  forall a b c d : Z,
    sl4_ZeqT (a * d)%Z (c * b)%Z ->
    sum (sl4_ZneT a 0%Z) (sl4_ZneT b 0%Z) ->
    sum (sl4_ZneT c 0%Z) (sl4_ZneT d 0%Z) ->
    sl4_ZeqT (Z.abs d / Z.gcd (Z.abs c) (Z.abs d))%Z
             (Z.abs b / Z.gcd (Z.abs a) (Z.abs b))%Z.
Proof.
  intros a b c d Hdet Hnz1 Hnz2.
  assert (Hprod : (a * d)%Z = (c * b)%Z).
  { assert (Hb : Z.eqb (a * d)%Z (c * b)%Z = true)
      by (destruct Hdet; reflexivity).
    exact (proj1 (Z.eqb_eq (a * d)%Z (c * b)%Z) Hb). }
  assert (Hnz1p : (a <> 0%Z \/ b <> 0%Z)%Z).
  { destruct Hnz1 as [H|H].
    - left. assert (Hb : Z.eqb a 0%Z = false) by (destruct H; reflexivity).
      exact (proj1 (Z.eqb_neq a 0%Z) Hb).
    - right. assert (Hb : Z.eqb b 0%Z = false) by (destruct H; reflexivity).
      exact (proj1 (Z.eqb_neq b 0%Z) Hb). }
  assert (Hnz2p : (c <> 0%Z \/ d <> 0%Z)%Z).
  { destruct Hnz2 as [H|H].
    - left. assert (Hb : Z.eqb c 0%Z = false) by (destruct H; reflexivity).
      exact (proj1 (Z.eqb_neq c 0%Z) Hb).
    - right. assert (Hb : Z.eqb d 0%Z = false) by (destruct H; reflexivity).
      exact (proj1 (Z.eqb_neq d 0%Z) Hb). }
  (* the absolute-value product identity |a|*|d| = |c|*|b| *)
  assert (HADCB : (Z.abs a * Z.abs d = Z.abs c * Z.abs b)%Z).
  { rewrite <- (Z.abs_mul a d), <- (Z.abs_mul c b).
    rewrite Hprod. reflexivity. }
  assert (Hg1 : (0 < Z.gcd (Z.abs a) (Z.abs b))%Z).
  { assert (Hb : Z.ltb 0 (Z.gcd (Z.abs a) (Z.abs b)) = true)
      by (destruct (planb4_sl4_w2_gcd_pos_of_row_nz a b Hnz1); reflexivity).
    exact (proj1 (Z.ltb_lt 0%Z (Z.gcd (Z.abs a) (Z.abs b))) Hb). }
  assert (Hg2 : (0 < Z.gcd (Z.abs c) (Z.abs d))%Z).
  { assert (Hb : Z.ltb 0 (Z.gcd (Z.abs c) (Z.abs d)) = true)
      by (destruct (planb4_sl4_w2_gcd_pos_of_row_nz c d Hnz2); reflexivity).
    exact (proj1 (Z.ltb_lt 0%Z (Z.gcd (Z.abs c) (Z.abs d))) Hb). }
  assert (Habsd_ge0 : (0 <= Z.abs d)%Z) by apply Z.abs_nonneg.
  assert (Habsb_ge0 : (0 <= Z.abs b)%Z) by apply Z.abs_nonneg.
  destruct (Z.eq_dec (Z.abs b) 0%Z) as [HB0|HBne].
  - (* degenerate branch: b = 0 forces d = 0, both quotients vanish.   *)
    assert (Hb0 : b = 0%Z)
      by (destruct b as [|p|p]; [reflexivity
                                | cbn in HB0; discriminate HB0
                                | cbn in HB0; discriminate HB0]).
    assert (HAne : Z.abs a <> 0%Z).
    { intro Habs0. destruct Hnz1p as [Hx|Hy].
      - apply Hx. destruct a as [|p|p].
        + reflexivity.
        + cbn in Habs0. discriminate Habs0.
        + cbn in Habs0. discriminate Habs0.
      - exact (Hy Hb0). }
    assert (HD0 : Z.abs d = 0%Z).
    { rewrite Hb0 in HADCB. cbn [Z.abs] in HADCB.
      rewrite Z.mul_0_r in HADCB.
      apply Z.mul_eq_0 in HADCB.
      destruct HADCB as [HA0|HD0x]; [|exact HD0x].
      exfalso. apply HAne. exact HA0. }
    assert (Hd0 : d = 0%Z)
      by (destruct d as [|p|p]; [reflexivity
                                | cbn in HD0; discriminate HD0
                                | cbn in HD0; discriminate HD0]).
    assert (HCne : Z.abs c <> 0%Z).
    { intro Habs0. destruct Hnz2p as [Hw|Hw].
      - apply Hw. destruct c as [|p|p].
        + reflexivity.
        + cbn in Habs0. discriminate Habs0.
        + cbn in Habs0. discriminate Habs0.
      - exact (Hw Hd0). }
    assert (Hfin : (Z.abs d / Z.gcd (Z.abs c) (Z.abs d))%Z
                 = (Z.abs b / Z.gcd (Z.abs a) (Z.abs b))%Z).
    { rewrite Hb0, Hd0.
      cbn [Z.abs].
      rewrite !Z.gcd_0_r.
      rewrite (Z.abs_eq (Z.abs c)) by apply Z.abs_nonneg.
      rewrite (Z.abs_eq (Z.abs a)) by apply Z.abs_nonneg.
      rewrite !Z.div_0_l by assumption.
      reflexivity. }
    unfold sl4_ZeqT. rewrite Hfin, Z.eqb_refl. apply sl4_id_refl.
  - (* main branch: |b| > 0 and |d| > 0; gcd scaling gives              *)
    (* g1*|d| = g2*|b|, and the two exact quotients agree.              *)
    assert (HB : (0 < Z.abs b)%Z)
      by (assert (Hge := Z.abs_nonneg b); lia).
    assert (HD : (0 < Z.abs d)%Z).
    { destruct (Z.eq_dec (Z.abs d) 0%Z) as [Hd0abs|Hdne].
      - exfalso.
        assert (Hd0x : d = 0%Z)
          by (destruct d as [|p|p]; [reflexivity
                                    | cbn in Hd0abs; discriminate Hd0abs
                                    | cbn in Hd0abs; discriminate Hd0abs]).
        rewrite Hd0x in HADCB. cbn [Z.abs] in HADCB.
        rewrite Z.mul_0_r in HADCB.
        symmetry in HADCB. apply Z.mul_eq_0 in HADCB.
        destruct HADCB as [HC0|HB0x].
        + destruct Hnz2p as [Hw|Hw].
          * apply Hw.
            destruct c as [|p|p]; cbn in HC0;
              [reflexivity | discriminate HC0 | discriminate HC0].
          * exact (Hw Hd0x).
        + lia.
      - assert (Hge := Z.abs_nonneg d). lia. }
    assert (Hs1 : (Z.gcd (Z.abs a * Z.abs d) (Z.abs b * Z.abs d)
                   = Z.gcd (Z.abs a) (Z.abs b) * Z.abs d)%Z)
      by (apply Z.gcd_mul_mono_r_nonneg; lia).
    assert (Hs2 : (Z.gcd (Z.abs c * Z.abs b) (Z.abs d * Z.abs b)
                   = Z.gcd (Z.abs c) (Z.abs d) * Z.abs b)%Z)
      by (apply Z.gcd_mul_mono_r_nonneg; lia).
    assert (Hs3 : (Z.gcd (Z.abs a * Z.abs d) (Z.abs b * Z.abs d)
                   = Z.gcd (Z.abs c * Z.abs b) (Z.abs d * Z.abs b))%Z).
    { rewrite HADCB, (Z.mul_comm (Z.abs b) (Z.abs d)). reflexivity. }
    assert (Hscale : (Z.gcd (Z.abs a) (Z.abs b) * Z.abs d
                      = Z.gcd (Z.abs c) (Z.abs d) * Z.abs b)%Z).
    { rewrite <- Hs1, <- Hs2. exact Hs3. }
    (* exact quotients, carried in Set: q1 := |b|/g1, q2 := |d|/g2; the  *)
    (* divisibility witnesses stay inside Prop-typed assert faces.       *)
    assert (Hb1 : Z.abs b
                  = (Z.gcd (Z.abs a) (Z.abs b)
                     * (Z.abs b / Z.gcd (Z.abs a) (Z.abs b)))%Z).
    { destruct (Z.gcd_divide_r (Z.abs a) (Z.abs b)) as [w Hw].
      assert (Hwe : (Z.abs b / Z.gcd (Z.abs a) (Z.abs b))%Z = w).
      { symmetry.
        apply (Z.div_unique (Z.abs b) (Z.gcd (Z.abs a) (Z.abs b)) w 0).
        - left. split; [apply Z.le_refl | exact Hg1].
        - rewrite Hw at 1. ring. }
      rewrite Hwe, Hw at 1. ring. }
    assert (Hb2 : Z.abs d
                  = (Z.gcd (Z.abs c) (Z.abs d)
                     * (Z.abs d / Z.gcd (Z.abs c) (Z.abs d)))%Z).
    { destruct (Z.gcd_divide_r (Z.abs c) (Z.abs d)) as [w Hw].
      assert (Hwe : (Z.abs d / Z.gcd (Z.abs c) (Z.abs d))%Z = w).
      { symmetry.
        apply (Z.div_unique (Z.abs d) (Z.gcd (Z.abs c) (Z.abs d)) w 0).
        - left. split; [apply Z.le_refl | exact Hg2].
        - rewrite Hw at 1. ring. }
      rewrite Hwe, Hw at 1. ring. }
    unfold sl4_ZeqT.
    (* substitute the exact quotients back into the scaled gcd identity,  *)
    (* replacing only the multiplicand positions.                         *)
    assert (Hsub : (Z.gcd (Z.abs a) (Z.abs b)
                    * (Z.gcd (Z.abs c) (Z.abs d)
                       * (Z.abs d / Z.gcd (Z.abs c) (Z.abs d)))
                    = Z.gcd (Z.abs c) (Z.abs d)
                    * (Z.gcd (Z.abs a) (Z.abs b)
                       * (Z.abs b / Z.gcd (Z.abs a) (Z.abs b))))%Z).
    { rewrite <- Hb2. rewrite <- Hb1. exact Hscale. }
    rewrite !Z.mul_assoc in Hsub.
    rewrite (Z.mul_comm (Z.gcd (Z.abs c) (Z.abs d))
                        (Z.gcd (Z.abs a) (Z.abs b))) in Hsub.
    assert (Hgg : (Z.gcd (Z.abs a) (Z.abs b) * Z.gcd (Z.abs c) (Z.abs d)
                   <> 0%Z)%Z).
    { intro Hc. apply Z.mul_eq_0 in Hc.
      destruct Hc as [Hc|Hc]; [lia | lia]. }
    assert (Hqq : (Z.abs d / Z.gcd (Z.abs c) (Z.abs d))%Z
                = (Z.abs b / Z.gcd (Z.abs a) (Z.abs b))%Z).
    { exact (proj1 (Z.mul_cancel_l
              ((Z.abs d / Z.gcd (Z.abs c) (Z.abs d))%Z)
              ((Z.abs b / Z.gcd (Z.abs a) (Z.abs b))%Z)
              ((Z.gcd (Z.abs a) (Z.abs b) * Z.gcd (Z.abs c) (Z.abs d))%Z)
              Hgg) Hsub). }
    rewrite Hqq, Z.eqb_refl. apply sl4_id_refl.
Defined.

(* ================================================================== *)
(* Section 3. The carrier-level weld: a zero determinant keeps the    *)
(*            reduced denominator invariant across the step.          *)
(* ================================================================== *)

Theorem planb4_sl4_w2_denom_stable_on_zero :
  forall n : nat,
    sl4_ZeqT (planb4_sl4_delta n) 0%Z ->
    sum (sl4_ZneT (planb4_g1_A n) 0%Z) (sl4_ZneT (planb4_g1_B n) 0%Z) ->
    sum (sl4_ZneT (planb4_g1_A (S n)) 0%Z)
                (sl4_ZneT (planb4_g1_B (S n)) 0%Z) ->
    sl4_ZeqT (planb4_sl4_denom_reduced (S n))
             (planb4_sl4_denom_reduced n).
Proof.
  intros n H0 Hnz1 Hnz2.
  unfold planb4_sl4_denom_reduced.
  exact (planb4_sl4_w2_row_denom_stable
           (planb4_g1_A n) (planb4_g1_B n)
           (planb4_g1_A (S n)) (planb4_g1_B (S n))
           (planb4_sl4_d5_sub_eq _ _ H0) Hnz1 Hnz2).
Defined.

(* ================================================================== *)
(* Section 4. The anchor criterion threshold grows by at least a      *)
(*            factor 4 per step (pure arithmetic, no premises).       *)
(* ================================================================== *)

Lemma planb4_sl4_w2_threshold_step :
  forall n : nat,
    sl4_ZleT (2 ^ ((Z.of_nat n * 5 - 1) / 2) * 4)%Z
             (2 ^ ((Z.of_nat (S n) * 5 - 1) / 2))%Z.
Proof.
  intros n.
  assert (Hle : (2 ^ ((Z.of_nat n * 5 - 1) / 2) * 4
                 <= 2 ^ ((Z.of_nat (S n) * 5 - 1) / 2))%Z).
  { destruct n as [|m].
    - (* n = 0: both sides are ground values. *)
      vm_compute. discriminate.
    - (* n = S m >= 1: the floor-exponent arithmetic path. *)
      rewrite (Nat2Z.inj_succ (S m)).
      assert (Hge1 : (1 <= Z.of_nat (S m))%Z)
        by (rewrite Nat2Z.inj_succ; change ((1 <= Z.of_nat m + 1)%Z); lia).
      assert (Ha0 : (0 <= Z.of_nat (S m) * 5 - 1)%Z) by lia.
      assert (He0 : (0 <= (Z.of_nat (S m) * 5 - 1) / 2)%Z)
        by (apply Z.div_pos; lia).
      assert (Hsplit :
        ((Z.of_nat (S m) * 5 - 1) / 2 + 2
         = ((Z.of_nat (S m) * 5 - 1) + 2 * 2) / 2)%Z).
      { replace (((Z.of_nat (S m) * 5 - 1) + 2 * 2)%Z)
          with ((2 * 2 + ((Z.of_nat (S m) * 5 - 1) + 0))%Z) by lia.
        rewrite Z.add_0_r, Z.div_add_l by lia. lia. }
      assert (He : ((Z.of_nat (S m) * 5 - 1) / 2 + 2
                    <= (Z.succ (Z.of_nat (S m)) * 5 - 1) / 2)%Z).
      { rewrite Hsplit. apply Z.div_le_mono; lia. }
      assert (Hpow : (2 ^ ((Z.of_nat (S m) * 5 - 1) / 2) * 4
                      = 2 ^ ((Z.of_nat (S m) * 5 - 1) / 2 + 2))%Z).
      { replace 4%Z with (2 ^ 2)%Z by reflexivity.
        symmetry. apply Z.pow_add_r; [exact He0 | lia]. }
      rewrite Hpow.
      apply Z.pow_le_mono_r; [lia | exact He]. }
  unfold sl4_ZleT.
  rewrite (proj2 (Z.leb_le (2 ^ ((Z.of_nat n * 5 - 1) / 2) * 4)%Z
                           (2 ^ ((Z.of_nat (S n) * 5 - 1) / 2))%Z) Hle).
  apply sl4_id_refl.
Defined.

(* ================================================================== *)
(* Section 5. The packaged weld: the landed proportionality witness   *)
(*            and the denominator invariance in one consumption shape.*)
(* ================================================================== *)

Theorem planb4_sl4_w2_propweld :
  forall n : nat,
    sl4_ZeqT (planb4_sl4_delta n) 0%Z ->
    sum (sl4_ZneT (planb4_g1_A n) 0%Z) (sl4_ZneT (planb4_g1_B n) 0%Z) ->
    sum (sl4_ZneT (planb4_g1_A (S n)) 0%Z)
                (sl4_ZneT (planb4_g1_B (S n)) 0%Z) ->
    prod (sigT (fun l : Q =>
           prod (sl4_QeqT (inject_Z (planb4_g1_A (S n)))
                          (Qmult l (inject_Z (planb4_g1_A n))))
                (sl4_QeqT (inject_Z (planb4_g1_B (S n)))
                          (Qmult l (inject_Z (planb4_g1_B n))))))
         (sl4_ZeqT (planb4_sl4_denom_reduced (S n))
                   (planb4_sl4_denom_reduced n)).
Proof.
  intros n H0 Hnz1 Hnz2.
  split.
  - unfold planb4_sl4_delta in H0.
    exact (planb4_sl4_d5_rank1_pair (planb4_g1_A n) (planb4_g1_B n)
             (planb4_g1_A (S n)) (planb4_g1_B (S n)) H0 Hnz1).
  - exact (planb4_sl4_w2_denom_stable_on_zero n H0 Hnz1 Hnz2).
Defined.

(* ================================================================== *)
(* Section 6. Anchor-form consumption faces: what the weld lets the   *)
(*            denominator anchor family conclude across a zero step.  *)
(* ================================================================== *)

(* A certified bound at n carries verbatim to the next step: under a  *)
(* zero determinant the denominator is frozen, so the certified       *)
(* threshold_n lower bound keeps holding at S n (the threshold itself *)
(* grows, which is the registered tension consumed downstream).       *)
Theorem planb4_sl4_w2_zero_step_threshold_carry :
  forall n : nat,
    sl4_ZeqT (planb4_sl4_delta n) 0%Z ->
    sum (sl4_ZneT (planb4_g1_A n) 0%Z) (sl4_ZneT (planb4_g1_B n) 0%Z) ->
    sum (sl4_ZneT (planb4_g1_A (S n)) 0%Z)
                (sl4_ZneT (planb4_g1_B (S n)) 0%Z) ->
    sl4_ZleT (2 ^ ((Z.of_nat n * 5 - 1) / 2))%Z
             (planb4_sl4_denom_reduced n) ->
    sl4_ZleT (2 ^ ((Z.of_nat n * 5 - 1) / 2))%Z
             (planb4_sl4_denom_reduced (S n)).
Proof.
  intros n H0 Hnz1 Hnz2 Hanc.
  assert (Hd : planb4_sl4_denom_reduced (S n) = planb4_sl4_denom_reduced n).
  { assert (Hb : Z.eqb (planb4_sl4_denom_reduced (S n))
                       (planb4_sl4_denom_reduced n) = true)
      by (destruct (planb4_sl4_w2_denom_stable_on_zero n H0 Hnz1 Hnz2);
          reflexivity).
    exact (proj1 (Z.eqb_eq _ _) Hb). }
  rewrite Hd. exact Hanc.
Defined.

(* If the next-step anchor form holds, a zero step forces the current *)
(* denominator to clear a quadrupled threshold: the frozen value must *)
(* clear the grown criterion.                                         *)
Theorem planb4_sl4_w2_zero_step_clears_quadruple :
  forall n : nat,
    sl4_ZeqT (planb4_sl4_delta n) 0%Z ->
    sum (sl4_ZneT (planb4_g1_A n) 0%Z) (sl4_ZneT (planb4_g1_B n) 0%Z) ->
    sum (sl4_ZneT (planb4_g1_A (S n)) 0%Z)
                (sl4_ZneT (planb4_g1_B (S n)) 0%Z) ->
    sl4_ZleT (2 ^ ((Z.of_nat (S n) * 5 - 1) / 2))%Z
             (planb4_sl4_denom_reduced (S n)) ->
    sl4_ZleT (2 ^ ((Z.of_nat n * 5 - 1) / 2) * 4)%Z
             (planb4_sl4_denom_reduced n).
Proof.
  intros n H0 Hnz1 Hnz2 Hanc.
  assert (Hanc_le : (2 ^ ((Z.of_nat (S n) * 5 - 1) / 2)
                     <= planb4_sl4_denom_reduced (S n))%Z).
  { assert (Hb : Z.leb (2 ^ ((Z.of_nat (S n) * 5 - 1) / 2))
                       (planb4_sl4_denom_reduced (S n)) = true)
      by (destruct Hanc; reflexivity).
    exact (proj1 (Z.leb_le _ _) Hb). }
  assert (Hd : planb4_sl4_denom_reduced (S n) = planb4_sl4_denom_reduced n).
  { assert (Hb : Z.eqb (planb4_sl4_denom_reduced (S n))
                       (planb4_sl4_denom_reduced n) = true)
      by (destruct (planb4_sl4_w2_denom_stable_on_zero n H0 Hnz1 Hnz2);
          reflexivity).
    exact (proj1 (Z.eqb_eq _ _) Hb). }
  assert (Hle : (2 ^ ((Z.of_nat n * 5 - 1) / 2) * 4
                 <= planb4_sl4_denom_reduced n)%Z).
  { apply Z.le_trans with (2 ^ ((Z.of_nat (S n) * 5 - 1) / 2))%Z.
    - assert (Hb : Z.leb (2 ^ ((Z.of_nat n * 5 - 1) / 2) * 4)
                         (2 ^ ((Z.of_nat (S n) * 5 - 1) / 2)) = true)
        by (destruct (planb4_sl4_w2_threshold_step n); reflexivity).
      exact (proj1 (Z.leb_le _ _) Hb).
    - rewrite Hd in Hanc_le. exact Hanc_le. }
  unfold sl4_ZleT.
  rewrite (proj2 (Z.leb_le (2 ^ ((Z.of_nat n * 5 - 1) / 2) * 4)%Z
                           (planb4_sl4_denom_reduced n)) Hle).
  apply sl4_id_refl.
Defined.

(* ================================================================== *)
(* Section 7. Assumption audit (kernel verdicts, printed at build).   *)
(* ================================================================== *)

Print Assumptions planb4_sl4_w2_div_exact.
Print Assumptions planb4_sl4_w2_gcd_pos_of_row_nz.
Print Assumptions planb4_sl4_w2_row_denom_stable.
Print Assumptions planb4_sl4_w2_denom_stable_on_zero.
Print Assumptions planb4_sl4_w2_threshold_step.
Print Assumptions planb4_sl4_w2_propweld.
Print Assumptions planb4_sl4_w2_zero_step_threshold_carry.
Print Assumptions planb4_sl4_w2_zero_step_clears_quadruple.

(* ============ end of the zero-determinant weld face ================ *)
