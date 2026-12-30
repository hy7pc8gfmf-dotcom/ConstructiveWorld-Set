(* Mission. pi_norm_ladder_down4 module (pi-normality breakthrough campaign,
   seat ln2-down4, ticket math-ladder-down4-w071): the fourth consumption
   layer; consumes the layer-3 faces by name and discharges the layer-3
   program-level next actions. Five face classes: (1) parity and valuation
   helpers (odd*odd, odd-odd difference, v2d negation invariance);
   (2) ring-bite corollaries: pair-product exactness 4*odd, pair-difference
   4-divisibility, the product-exactness theorem
   LF(1,1,2^j) * LF(1,1,2^j') = 2^(j+j'+8)*odd; (3) stop-face downstream
   bridge (negative-x Z.rem = -2^k, small-band dichotomy, uniform batch
   stop theorem); (4) mod-16 band corollaries: cap-4 profile
   [0,1,2,3,4], band-multiplication exactness, the 15[16] mod-32 split,
   deep pins; (5) exact doubling readings v2d 16 = j+4 (j = 2..12), Qed-sealed.
   Honest anchor (E-a): NO normality claim in any base; no open question is
   discharged beyond the consumed layer-3 one; no new unproven statement face.
   Dependencies. Stdlib (ZArith, Lia) and the single-root closure
   pi_norm_v2_pn_ge3 + pi_norm_linform_ladder + pi_norm_linform_downstream
   + pi_norm_ladder_down2..3 (md5-verified closure).
   References. Work order push-071, seat ln2-down4 (ticket
   math-ladder-down4-w071); shared canon SHARED-PI-NORM-v8.md (md5 684695d9,
   batch PI-NORM-BREAKTHROUGH); upstream face pi_norm_ladder_down3.v (seat
   ln2-down3, layer 3); literals pre-verified (python -I,
   out/preverify_down4.log, 45 checks ALL_OK).
   Constructivity. scan-clean: assumption-free, sorry-free, no
   vm_cast_no_check, no Reals, no bare-Prop data statements; statements
   ride Z/nat/bool Set faces with boolean predicates and existential Z
   witnesses; algebra faces end in Defined; vm_compute faces Qed-sealed
   (canon v8 s14.3); no Print or Compute block.
   Build. bare rocq compile (Rocq 9.3, opam) -Q <this src> "" over the topo
   order pi_norm_v2_pn_ge3 + pi_norm_linform_ladder + pi_norm_linform_downstream
   + pi_norm_ladder_down2..4 ; then rocqchk -o -bytecode-compiler yes. *)













Require Import Stdlib.ZArith.ZArith.
From Stdlib Require Import Lia List.
Import ListNotations.
Require Import pi_norm_v2_pn_ge3.
Require Import pi_norm_linform_ladder.
Require Import pi_norm_linform_downstream.
Require Import pi_norm_ladder_down2.
Require Import pi_norm_ladder_down3.

Open Scope Z_scope.

(* ===== *) (* Section 1. Parity and valuation helpers (theorem level). *)

(* Odd times odd is odd: the two-witness core of every product-exactness
   corollary below. Next verifiable action: none - consumed downstream. *)
Lemma d4_odd_mul_odd : forall a b : Z,
  Z.odd a = true -> Z.odd b = true -> Z.odd (a * b) = true.
Proof.
  intros a b Ha Hb.
  destruct (odd_exists_2a1 a Ha) as [x Hx].
  destruct (odd_exists_2a1 b Hb) as [y Hy].
  rewrite Hx, Hy.
  replace ((2 * x + 1) * (2 * y + 1)) with (2 * (2 * x * y + x + y) + 1) by ring.
  apply Z.odd_odd.
Defined.

(* Odd minus odd is even: the two-witness core of the pair-difference face. *)
Lemma d4_odd_diff_even : forall a b : Z,
  Z.odd a = true -> Z.odd b = true -> exists g : Z, a - b = 2 * g.
Proof.
  intros a b Ha Hb.
  destruct (odd_exists_2a1 a Ha) as [x Hx].
  destruct (odd_exists_2a1 b Hb) as [y Hy].
  exists (x - y). rewrite Hx, Hy.
  replace ((2 * x + 1) - (2 * y + 1)) with (2 * (x - y)) by ring.
  reflexivity.
Defined.

(* v2d is invariant under negation (the tower recurses only on the even
   branch, where the floor-half satisfies div2(-x) = -div2(x); the odd
   branch never recurses, so the b2z odd-bit never bites). Rebuilt on the
   registered Z.div2_odd decomposition - Z.div2_opp_l has zero registration
   in this stdlib (live probe, receipt-probe-stdlib.log). *)
Lemma d4_v2d_opp : forall (K : nat) (x : Z), v2d K x = v2d K (- x).
Proof.
  induction K as [|K IH]; intro x.
  - reflexivity.
  - cbn [v2d]. rewrite Z.odd_opp. destruct (Z.odd x) eqn:E.
    + reflexivity.
    + assert (Hd : Z.div2 (- x) = - Z.div2 x).
      { pose proof (Z.div2_odd x) as H1. pose proof (Z.div2_odd (- x)) as H2.
        rewrite E in H1. rewrite Z.odd_opp in H2. rewrite E in H2.
        cbn [Z.b2z] in H1, H2. lia. }
      rewrite Hd, IH. reflexivity.
Defined.

(* Exact-valuation cap stability: an exact tier at exponent k keeps its
   exact reading k under ANY cap K >= k (the layer-2 exact faces read the
   same at every higher cap). This is the uniform-cap engine of the band
   profile and the doubling extension below. *)
Lemma d4_v2d_exact_stable : forall (K k : nat) (c t : Z),
  (k <= K)%nat -> c = 2 ^ Z.of_nat k -> Z.odd t = true -> v2d K (c * t) = k.
Proof.
  induction K as [|K IH]; intros k c t Hle Hc Hodd.
  - assert (Hk0 : k = 0%nat) by lia. subst k. rewrite Hc.
    rewrite Z.pow_0_r, Z.mul_1_l. reflexivity.
  - destruct k as [|k'].
    + rewrite Hc, Z.pow_0_r, Z.mul_1_l. cbn [v2d]. rewrite Hodd. reflexivity.
    + rewrite Hc, Nat2Z.inj_succ, Z.pow_succ_r by lia.
      rewrite <- Z.mul_assoc. cbn [v2d].
      rewrite Z.odd_even, div2_double_gen.
      f_equal. apply IH; [lia | reflexivity | exact Hodd].
Defined.

(* ===== *) (* Section 2. Ring-bite corollaries: pair products, pair differences, and the
   product-exactness theorem (theorem level). *)

(* Pair product of two j>=2 ring-bite values: each is 2*odd (consumed), so
   the product is 4*odd - exact depth 2, zero slack. Next verifiable
   action: the same two-witness form at triple products (cast below). *)
Lemma d4_bite_pair_mul_two_odd : forall j j' : nat,
  (2 <= j)%nat -> (2 <= j')%nat ->
  exists w : Z,
    (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j))
    * (Dodd (2 ^ Z.of_nat j') + q (2 ^ Z.of_nat j')) = 4 * w /\ Z.odd w = true.
Proof.
  intros j j' Hj Hj'.
  destruct (d3_inner_sum_pow2_two_odd j Hj) as [h1 [E1 O1]].
  destruct (d3_inner_sum_pow2_two_odd j' Hj') as [h2 [E2 O2]].
  exists (h1 * h2). split.
  - rewrite E1, E2. ring.
  - exact (d4_odd_mul_odd h1 h2 O1 O2).
Defined.

(* Pair difference of two j>=2 ring-bite values: 2*odd minus 2*odd is
   4-divisible (odd minus odd is even). *)
Lemma d4_bite_pair_diff_even4 : forall j j' : nat,
  (2 <= j)%nat -> (2 <= j')%nat ->
  exists g : Z,
    (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j))
    - (Dodd (2 ^ Z.of_nat j') + q (2 ^ Z.of_nat j')) = 4 * g.
Proof.
  intros j j' Hj Hj'.
  destruct (d3_inner_sum_pow2_two_odd j Hj) as [h1 [E1 O1]].
  destruct (d3_inner_sum_pow2_two_odd j' Hj') as [h2 [E2 O2]].
  destruct (d4_odd_diff_even h1 h2 O1 O2) as [g Hg].
  exists g. rewrite E1, E2.
  replace (2 * h1 - 2 * h2) with (2 * (h1 - h2)) by ring.
  rewrite Hg. ring.
Defined.

(* The product-exactness theorem (the layer-3 program-level next action,
   discharged here at theorem level): for j, j' >= 2 both rung values are
   2^(tier)*odd with zero slack, so the product is 2^(j+j'+8)*odd. *)
Lemma d4_lf_pair_mul_exact_A1B1 : forall j j' : nat,
  (2 <= j)%nat -> (2 <= j')%nat ->
  exists w : Z,
    LF 1 1 (2 ^ Z.of_nat j) * LF 1 1 (2 ^ Z.of_nat j')
    = 2 ^ Z.of_nat (Nat.add (Nat.add j j') 8) * w /\ Z.odd w = true.
Proof.
  intros j j' Hj Hj'.
  destruct (d3_lf_exact_rung_A1B1 j Hj) as [w1 [E1 O1]].
  destruct (d3_lf_exact_rung_A1B1 j' Hj') as [w2 [E2 O2]].
  exists (w1 * w2). split.
  - rewrite E1, E2.
    assert (He : Z.of_nat (Nat.add (Nat.add j j') 8)
                 = Z.of_nat (Nat.add j 4) + Z.of_nat (Nat.add j' 4)).
    { replace (Nat.add (Nat.add j j') 8) with (Nat.add (Nat.add j 4) (Nat.add j' 4))
        by lia.
      rewrite Nat2Z.inj_add. reflexivity. }
    rewrite He, Z.pow_add_r by lia. ring.
  - exact (d4_odd_mul_odd w1 w2 O1 O2).
Defined.

(* Triple iteration: three rung values multiply to 2^(j+j'+j''+12)*odd -
   the closure face is genuinely closed under finite products. *)
Lemma d4_lf_triple_mul_exact_A1B1 : forall j j' j'' : nat,
  (2 <= j)%nat -> (2 <= j')%nat -> (2 <= j'')%nat ->
  exists w : Z,
    LF 1 1 (2 ^ Z.of_nat j) * LF 1 1 (2 ^ Z.of_nat j') * LF 1 1 (2 ^ Z.of_nat j'')
    = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add j j') j'') 12) * w /\ Z.odd w = true.
Proof.
  intros j j' j'' Hj Hj' Hj''.
  destruct (d3_lf_exact_rung_A1B1 j Hj) as [w1 [E1 O1]].
  destruct (d3_lf_exact_rung_A1B1 j' Hj') as [w2 [E2 O2]].
  destruct (d3_lf_exact_rung_A1B1 j'' Hj'') as [w3 [E3 O3]].
  assert (Ow12 : Z.odd (w1 * w2) = true) by (apply d4_odd_mul_odd; assumption).
  exists (w1 * w2 * w3). split.
  - rewrite E1, E2, E3.
    assert (He : Z.of_nat (Nat.add (Nat.add (Nat.add j j') j'') 12)
                 = Z.of_nat (Nat.add j 4)
                   + (Z.of_nat (Nat.add j' 4) + Z.of_nat (Nat.add j'' 4))).
    { replace (Nat.add (Nat.add (Nat.add j j') j'') 12)
        with (Nat.add (Nat.add (Nat.add j 4) (Nat.add j' 4)) (Nat.add j'' 4))
        by lia.
      rewrite !Nat2Z.inj_add. lia. }
    rewrite He, !Z.pow_add_r by lia. ring.
  - apply d4_odd_mul_odd; [exact Ow12 | exact O3].
Defined.

(* Value pin of the product-exactness theorem at the (16,32) coordinate:
   2^17 * odd core 5422571078436585, agreeing first-hand with the layer-3
   reading pin d3_pair_mul_value_16_32 (independent machine re-derivation).
   Qed-sealed (pilot reading level). *)
Lemma d4_lf_pair_mul_value_16_32 :
  LF 1 1 16 * LF 1 1 32 = 131072 * 5422571078436585 /\
  Z.odd 5422571078436585 = true /\
  131072 = 2 ^ Z.of_nat (Nat.add (Nat.add 4 5) 8).
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ===== *) (* Section 3. The stop-face downstream bridge (theorem level, with one Qed value
   battery). *)

(* Negative-x companion of the layer-3 stop-face conversion: for x <= 0 the
   one-level-past stop hands the truncated remainder -2^k (the layer-3
   program item; the positive companion d3_stop_rem_pos rides the sign
   through v2d negation invariance and the registered Z.rem_opp_l). *)
Lemma d4_stop_rem_neg : forall (k : nat) (x : Z),
  x <= 0 -> v2d (S k) x = k -> Z.rem x (2 ^ Z.of_nat (S k)) = - 2 ^ Z.of_nat k.
Proof.
  intros k x Hx H.
  assert (Hpos : 0 <= - x) by lia.
  assert (Hy : v2d (S k) (- x) = k)
    by (exact (eq_trans (eq_sym (d4_v2d_opp (S k) x)) H)).
  pose proof (d3_stop_rem_pos k (- x) Hpos Hy) as Hr.
  assert (Hb : 2 ^ Z.of_nat (S k) <> 0)
    by (pose proof (Z.pow_pos_nonneg 2 (Z.of_nat (S k))); lia).
  assert (Hxr : x = - (- x)) by ring.
  rewrite Hxr, (Z.rem_opp_l (- x) (2 ^ Z.of_nat (S k)) Hb), Hr. reflexivity.
Defined.

(* The small-band dichotomy (the layer-3 two-sided-band next action): an
   exact stop at v2d (S k) x = k inside the window [0, 2^(S (S k))) pins x
   to exactly one of the two endpoints of the h in [0,1] band. *)
Lemma d4_stop_small_band : forall (k : nat) (x : Z),
  0 <= x -> x < 2 ^ Z.of_nat (S (S k)) -> v2d (S k) x = k ->
  x = 2 ^ Z.of_nat k \/ x = 3 * 2 ^ Z.of_nat k.
Proof.
  intros k x H0 Hlt H.
  destruct (d3_stop_decompose k x H) as [h Hh].
  assert (Hk0 : 0 < 2 ^ Z.of_nat k) by (apply Z.pow_pos_nonneg; lia).
  assert (Hbp : 0 < 2 ^ Z.of_nat (S k)) by (apply Z.pow_pos_nonneg; lia).
  assert (Hbrel : 2 ^ Z.of_nat (S k) = 2 * 2 ^ Z.of_nat k)
    by (rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; reflexivity).
  assert (Hb2 : 2 ^ Z.of_nat (S (S k)) = 2 * 2 ^ Z.of_nat (S k))
    by (rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; reflexivity).
  remember (2 ^ Z.of_nat (S k) * h) as M eqn:HM.
  assert (Hcase : h = 0 \/ 0 < h \/ h < 0) by lia.
  destruct Hcase as [Hh0 | [Hhpos | Hhneg]].
  - rewrite Hh0 in HM. rewrite Z.mul_0_r in HM.
    left. rewrite Hh, HM. ring.
  - assert (Hhband : h = 1 \/ 2 <= h) by lia.
    destruct Hhband as [Hh1 | Hle2].
    + rewrite Hh1 in HM. rewrite Z.mul_1_r in HM.
      right. rewrite Hh, HM, Hbrel. ring.
    + pose proof (proj1 (Z.mul_le_mono_pos_l 2 h (2 ^ Z.of_nat (S k)) Hbp) Hle2)
        as Hmono2.
      rewrite <- HM in Hmono2.
      replace (2 ^ Z.of_nat (S k) * 2) with (2 * 2 ^ Z.of_nat (S k)) in Hmono2
        by ring.
      rewrite Hh in Hlt. rewrite Hb2 in Hlt. lia.
  - assert (Hle : h <= -1) by lia.
    pose proof (proj1 (Z.mul_le_mono_pos_l h (-1) (2 ^ Z.of_nat (S k)) Hbp) Hle)
      as Hmono.
    rewrite <- HM in Hmono.
    replace (2 ^ Z.of_nat (S k) * -1) with (- (2 ^ Z.of_nat (S k))) in Hmono
      by ring.
    rewrite Hh in H0. lia.
Defined.

(* Uniform batch stop-instance theorem: every j >= 2 rung value stops one
   level past j+4 and decomposes (the layer-3 batch next action, stated at
   its full range; the five-slot window j=2..6 below pins the values). *)
Lemma d4_stop_batch_uniform : forall j : nat, (2 <= j)%nat ->
  exists h : Z,
    LF 1 1 (2 ^ Z.of_nat j)
    = 2 ^ Z.of_nat (S (Nat.add j 4)) * h + 2 ^ Z.of_nat (Nat.add j 4).
Proof.
  intros j Hj. apply d3_lf_stop_decompose_A1B1. exact Hj.
Defined.

(* Five-slot value battery of the batch stop instances at j = 2..6
   (h = 52840/669377/9491827/142822103/2215450015). Qed-sealed (pilot
   reading level). Next verifiable action: none - the uniform theorem
   already covers the whole family; the battery pins the window values. *)
Lemma d4_stop_batch_values :
  exists h2 h3 h4 h5 h6 : Z,
    LF 1 1 4 = 128 * h2 + 64 /\ LF 1 1 8 = 256 * h3 + 128 /\
    LF 1 1 16 = 512 * h4 + 256 /\ LF 1 1 32 = 1024 * h5 + 512 /\
    LF 1 1 64 = 2048 * h6 + 1024.
Proof.
  exists 52840, 669377, 9491827, 142822103, 2215450015.
  repeat split; vm_compute; reflexivity.
Qed.

(* ===== *) (* Section 4. mod-16 band corollaries: uniform cap profile, band products, and the
   15[16] mod-32 split (theorem level, one Qed battery). *)

(* Uniform cap-4 five-band profile: the five mod-16 bands read exactly
   [0,1,2,3,4] at the common cap 4 (exact tiers lifted by the cap
   stability; the 15[16] band rides its cap form). This separates all five
   bands by one number - the partition is a genuine five-class
   stratification. Next verifiable action: the 15[16] exact-depth split
   below advances it one level. *)
Lemma d4_band_cap4_profile : forall m0 : Z,
  v2d 4%nat (q (2 * m0)) = 0%nat /\
  v2d 4%nat (q (4 * m0 + 1)) = 1%nat /\
  v2d 4%nat (q (8 * m0 + 3)) = 2%nat /\
  v2d 4%nat (q (16 * m0 + 7)) = 3%nat /\
  v2d 4%nat (q (16 * m0 + 15)) = 4%nat.
Proof.
  intro m0. repeat split.
  - cbn [v2d]. rewrite q_2u_odd. reflexivity.
  - replace (q (4 * m0 + 1)) with (2 * (960 * m0 * m0 + 782 * m0 + 159))
      by (unfold q; ring).
    apply (d4_v2d_exact_stable 4%nat 1%nat 2%Z (960 * m0 * m0 + 782 * m0 + 159));
      [lia | reflexivity | ].
    replace (960 * m0 * m0 + 782 * m0 + 159)
      with (2 * (480 * m0 * m0 + 391 * m0 + 79) + 1) by ring.
    apply Z.odd_odd.
  - replace (q (8 * m0 + 3)) with (4 * (1920 * m0 * m0 + 1742 * m0 + 395))
      by (unfold q; ring).
    apply (d4_v2d_exact_stable 4%nat 2%nat 4%Z (1920 * m0 * m0 + 1742 * m0 + 395));
      [lia | reflexivity | ].
    replace (1920 * m0 * m0 + 1742 * m0 + 395)
      with (2 * (960 * m0 * m0 + 871 * m0 + 197) + 1) by ring.
    apply Z.odd_odd.
  - replace (q (16 * m0 + 7)) with (8 * (3840 * m0 * m0 + 3662 * m0 + 873))
      by (unfold q; ring).
    apply (d4_v2d_exact_stable 4%nat 3%nat 8%Z (3840 * m0 * m0 + 3662 * m0 + 873));
      [lia | reflexivity | ].
    replace (3840 * m0 * m0 + 3662 * m0 + 873)
      with (2 * (1920 * m0 * m0 + 1831 * m0 + 436) + 1) by ring.
    apply Z.odd_odd.
  - replace (q (16 * m0 + 15)) with (16 * (1920 * m0 * m0 + 3751 * m0 + 1832))
      by (unfold q; ring).
    apply (v2d_cap_pow2g 4%nat 16%Z (1920 * m0 * m0 + 3751 * m0 + 1832)).
    reflexivity.
Defined.

(* Band-multiplication exactness, first pair: an even-band value (odd) times
   a 3[8]-band value (4*odd) is 4*odd - exact depth 2. Next verifiable
   action: the ring-bite cross face below (cast). *)
Lemma d4_band_mul_even_3mod8_exact2 : forall m1 m2 : Z,
  exists w : Z, q (2 * m1) * q (8 * m2 + 3) = 4 * w /\ Z.odd w = true.
Proof.
  intros m1 m2.
  pose proof (q_even_n_odd_core m1) as H1.
  assert (H2 : q (8 * m2 + 3) = 4 * (1920 * m2 * m2 + 1742 * m2 + 395))
    by (unfold q; ring).
  assert (H3 : Z.odd (1920 * m2 * m2 + 1742 * m2 + 395) = true).
  { replace (1920 * m2 * m2 + 1742 * m2 + 395)
      with (2 * (960 * m2 * m2 + 871 * m2 + 197) + 1) by ring.
    apply Z.odd_odd. }
  exists ((1920 * m2 * m2 + 1742 * m2 + 395)
          * (2 * (240 * m1 * m1 + 151 * m1 + 23) + 1)).
  split.
  - rewrite H1, H2. ring.
  - apply d4_odd_mul_odd; [exact H3 | apply Z.odd_odd].
Defined.

(* Band-multiplication exactness, ring-bite cross face: a j>=2 bite value
   (2*odd) times a 3[8]-band value (4*odd) is 8*odd - exact depth 3. This
   is the direct corollary weaving the layer-3 ring bite into the band
   tower. Next verifiable action: the same weave at the 15[16] cap band
   (16*any) - castable by the identical two-witness form. *)
Lemma d4_bite_band_mul_exact3 : forall (j : nat) (m0 : Z), (2 <= j)%nat ->
  exists w : Z,
    (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j)) * q (8 * m0 + 3)
    = 8 * w /\ Z.odd w = true.
Proof.
  intros j m0 Hj.
  destruct (d3_inner_sum_pow2_two_odd j Hj) as [h [E1 O1]].
  assert (H2 : q (8 * m0 + 3) = 4 * (1920 * m0 * m0 + 1742 * m0 + 395))
    by (unfold q; ring).
  assert (H3 : Z.odd (1920 * m0 * m0 + 1742 * m0 + 395) = true).
  { replace (1920 * m0 * m0 + 1742 * m0 + 395)
      with (2 * (960 * m0 * m0 + 871 * m0 + 197) + 1) by ring.
    apply Z.odd_odd. }
  exists (h * (1920 * m0 * m0 + 1742 * m0 + 395)). split.
  - rewrite E1, H2. ring.
  - exact (d4_odd_mul_odd h (1920 * m0 * m0 + 1742 * m0 + 395) O1 H3).
Defined.

(* The 15[16]-band mod-32 split, odd half: the 31[32] subclass (16m+15 with
   m odd) reads exact 4 (the registered q_e4 restated in the split form).
   Next verifiable action: the even half below - it does NOT resolve
   uniformly, hence the two-level faces. *)
Lemma d4_band15_split_31mod32_exact4 : forall m0 : Z,
  v2d 5%nat (q (16 * (2 * m0 + 1) + 15)) = 4%nat.
Proof.
  intro m0. replace (16 * (2 * m0 + 1) + 15) with (32 * m0 + 31) by ring.
  apply q_e4.
Defined.

(* The 15[16]-band mod-32 split, even half with odd half-index: the
   15[32] subclass with m odd reads exact 5 (fresh closed form
   q(32m+15) = 32*(3840m^2+3751m+916), core odd exactly on m odd). This is
   the layer-3 open refinement advanced one level. *)
Lemma d4_band15_split_15mod32_oddm_exact5 : forall m0 : Z,
  Z.odd m0 = true -> v2d 6%nat (q (32 * m0 + 15)) = 5%nat.
Proof.
  intro m0. intro Hm.
  replace (q (32 * m0 + 15)) with (32 * (3840 * m0 * m0 + 3751 * m0 + 916))
    by (unfold q; ring).
  apply (v2d_exact_powg 5%nat 32%Z (3840 * m0 * m0 + 3751 * m0 + 916));
    [reflexivity | ].
  destruct (odd_exists_2a1 m0 Hm) as [m1 Hm1]. rewrite Hm1.
  replace (3840 * (2 * m1 + 1) * (2 * m1 + 1) + 3751 * (2 * m1 + 1) + 916)
    with (2 * (7680 * m1 * m1 + 11431 * m1 + 4253) + 1) by ring.
  apply Z.odd_odd.
Defined.

(* The split continued one level: the 79[128] subclass (64m+15 with m odd)
   reads exact 6 (closed form q(64m+15) = 64*(7680m^2+3751m+458), core odd
   exactly on m odd). *)
Lemma d4_band15_split_79mod128_exact6 : forall m0 : Z,
  Z.odd m0 = true -> v2d 7%nat (q (64 * m0 + 15)) = 6%nat.
Proof.
  intro m0. intro Hm.
  replace (q (64 * m0 + 15)) with (64 * (7680 * m0 * m0 + 3751 * m0 + 458))
    by (unfold q; ring).
  apply (v2d_exact_powg 6%nat 64%Z (7680 * m0 * m0 + 3751 * m0 + 458));
    [reflexivity | ].
  destruct (odd_exists_2a1 m0 Hm) as [m1 Hm1]. rewrite Hm1.
  replace (7680 * (2 * m1 + 1) * (2 * m1 + 1) + 3751 * (2 * m1 + 1) + 458)
    with (2 * (15360 * m1 * m1 + 19111 * m1 + 5944) + 1) by ring.
  apply Z.odd_odd.
Defined.

(* Deep reading pins of the 15[16]-band depth chain: the depths are
   NON-uniform along the even-half walk (7/5/6/5/9 at n = 15/47/79/111/143;
   machine truth, preverified out/preverify_down4.log). Qed-sealed (pilot
   reading level). Next verifiable action: probe the 15[2^t] even-half
   subclass recursion with python -I toward a uniform depth formula; the
   two theorem faces above are the first two rungs of that walk. *)
Lemma d4_band15_deep_pins :
  v2d 12%nat (q 15) = 7%nat /\ v2d 12%nat (q 47) = 5%nat /\
  v2d 12%nat (q 79) = 6%nat /\ v2d 12%nat (q 111) = 5%nat /\
  v2d 12%nat (q 143) = 9%nat.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ===== *) (* Section 5. The doubling walk extension: exact readings at cap 16 through j = 12
   (theorem level, one Qed battery). *)

(* Exact rung readings under the wider cap: for j = 2..12 the doubled rung
   value LF(1,1,2^j) carries v2 exactly j+4 with zero slack, read at the
   uniform cap 16 (cap stability). Extends the layer-3 profile theorem
   range by four rungs. Next verifiable action: push the window to the
   layer-3 negative-control coordinate family (j >= 13) by the same form -
   pure cap-stability consumption, no new dependency. *)
Lemma d4_doubling_exact_j2_j12 : forall j : nat,
  (2 <= j)%nat -> (j <= 12)%nat -> v2d 16%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4.
Proof.
  intros j Hj Hj12.
  destruct (d3_lf_exact_rung_A1B1 j Hj) as [w [Ew Ow]].
  rewrite Ew.
  apply (d4_v2d_exact_stable 16%nat (Nat.add j 4)%nat
           (2 ^ Z.of_nat (Nat.add j 4))%Z w);
    [lia | reflexivity | exact Ow].
Defined.

(* The cap-16 doubling profile through j = 12: 3 at the odd base, 8 at the
   anomalous j = 1, then 6..16 sitting exactly on the rung bound j+4 (the
   j >= 2 segment now theorem-consistent by the face above). Qed-sealed
   (pilot reading level). *)
Lemma d4_doubling_profile_cap16_j0_j12 :
  map (fun j => v2d 16%nat (LF 1 1 (2 ^ Z.of_nat j))) (seq 0 13)
  = (3::8::6::7::8::9::10::11::12::13::14::15::16::nil)%nat.
Proof. vm_compute. reflexivity. Qed.

(* ===== *) (* Section 6. One-face summary of the fourth consumption layer (theorem level) and
   the honest close. *)

(* One-face summary: every conjunct is machine-proven above or consumed
   from layer 3 by name. *)
Theorem d4_summary :
  ((forall j j' : nat, (2 <= j)%nat -> (2 <= j')%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j))
        * (Dodd (2 ^ Z.of_nat j') + q (2 ^ Z.of_nat j')) = 4 * w /\
        Z.odd w = true) /\
   (forall j j' : nat, (2 <= j)%nat -> (2 <= j')%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j) * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add (Nat.add j j') 8) * w /\ Z.odd w = true) /\
   (forall (k : nat) (x : Z),
      x <= 0 -> v2d (S k) x = k -> Z.rem x (2 ^ Z.of_nat (S k)) = - 2 ^ Z.of_nat k) /\
   (forall (k : nat) (x : Z),
      0 <= x -> x < 2 ^ Z.of_nat (S (S k)) -> v2d (S k) x = k ->
      x = 2 ^ Z.of_nat k \/ x = 3 * 2 ^ Z.of_nat k) /\
   (forall m0 : Z,
      v2d 4%nat (q (2 * m0)) = 0%nat /\ v2d 4%nat (q (4 * m0 + 1)) = 1%nat /\
      v2d 4%nat (q (8 * m0 + 3)) = 2%nat /\ v2d 4%nat (q (16 * m0 + 7)) = 3%nat /\
      v2d 4%nat (q (16 * m0 + 15)) = 4%nat) /\
   (forall (j : nat) (m0 : Z), (2 <= j)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j)) * q (8 * m0 + 3)
        = 8 * w /\ Z.odd w = true) /\
   (forall m0 : Z, v2d 5%nat (q (16 * (2 * m0 + 1) + 15)) = 4%nat) /\
   (forall m0 : Z, Z.odd m0 = true -> v2d 6%nat (q (32 * m0 + 15)) = 5%nat) /\
   (forall j : nat, (2 <= j)%nat -> (j <= 12)%nat ->
      v2d 16%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4)).
Proof.
  split; [intros j j' Hj Hj'; apply (d4_bite_pair_mul_two_odd j j' Hj Hj')|].
  split; [intros j j' Hj Hj'; apply (d4_lf_pair_mul_exact_A1B1 j j' Hj Hj')|].
  split; [exact d4_stop_rem_neg|].
  split; [exact d4_stop_small_band|].
  split; [exact d4_band_cap4_profile|].
  split; [intros j m0 Hj; apply (d4_bite_band_mul_exact3 j m0 Hj)|].
  split; [exact d4_band15_split_31mod32_exact4|].
  split; [exact d4_band15_split_15mod32_oddm_exact5|].
  exact d4_doubling_exact_j2_j12.
Defined.

(* ===== *) (* Section 7. Residual bookkeeping (E-a anchor, the honest close). *)

(* What this module does NOT deliver: any digit face of the +-1 gate family,
   and any claim about the normality of pi. The conditional bridge through
   bbp16_pending_face (campaign gap GAP-13a, the open level-5
   Bailey-Crandall wall) is not built, so the valuation layer delivered
   here stays valuation only.
   Layering ledger:
   - THEOREM level (proven faces): d4_odd_mul_odd, d4_odd_diff_even,
     d4_v2d_opp, d4_v2d_exact_stable, d4_bite_pair_mul_two_odd,
     d4_bite_pair_diff_even4, d4_lf_pair_mul_exact_A1B1,
     d4_lf_triple_mul_exact_A1B1, d4_stop_rem_neg, d4_stop_small_band,
     d4_stop_batch_uniform, d4_band_cap4_profile,
     d4_band_mul_even_3mod8_exact2, d4_bite_band_mul_exact3,
     d4_band15_split_31mod32_exact4, d4_band15_split_15mod32_oddm_exact5,
     d4_band15_split_79mod128_exact6, d4_doubling_exact_j2_j12, d4_summary.
   - PILOT READING level (pinned per-coordinate machine readings,
     Qed-sealed): d4_lf_pair_mul_value_16_32, d4_stop_batch_values,
     d4_band15_deep_pins, d4_doubling_profile_cap16_j0_j12.
   - OPEN-QUESTION level (comment only, never a statement face): none cast.
     The 15[16]-band depth chain beyond the two split faces stays open:
     the even-half walk reads non-uniformly (7/5/6/5/9 at 15/47/79/111/143)
     and no uniform depth formula is claimed. Next verifiable action:
     probe the 15[2^t] even-half subclass recursion with python -I (the
     odd-half rungs are already theorem level above).
   - PROGRAM level (direction, not a claim): the negative-x stop companion
     and the two-sided small band were PROGRAM items in layer 3 and are
     discharged at theorem level here; remaining program directions: the
     ring-bite times 15[16]-cap-band weave (16*any core, identical
     two-witness form), the j >= 13 doubling window, and the four-fold
     product-exactness iteration. Next verifiable action: cast
     d4_bite_capband_mul_exact4 riding d4_odd_mul_odd twice - pure
     two-witness algebra, no new upstream dependency.
   Zero normality language anywhere; no open question is discharged beyond the
   consumed one, lifted, or claimed as a face. *)
