(* Mission. pi_norm_ladder_down5 module: the fifth consumption layer over the
   linform ladder; consumes the layer-4 faces by name and discharges the
   layer-4 next actions. Five face classes: (1) parity helpers (triple and
   quadruple odd-product chains); (2) the Dodd(2^j)+q(2^j)=2*odd corollary
   chain over the consumed j>=2 exact bite (triple product 8*odd, quadruple
   product 16*odd, cross-tier weave bite * LF(1,1,2^j') = 2^(j'+5)*odd, pair
   sum 4-divisibility); (3) the cap-band weave (ring-bite times the
   15[16]-cap band, the odd 15[32] band, the odd 79[128] band, the 3[8]
   band); (4) mod-32 five-band coverage (uniform cap-5 profile [0,1,2,3,5],
   the consumed 31[32] uniform face restated, two fresh uniformly-odd closed
   forms reading exact 5 and 6 on ALL m); (5) the doubling walk (uniform-cap
   theorem v2d K (LF(1,1,2^j)) = j+4 for j >= 2, j+4 <= K; the j = 13..20
   window at cap 24 with its profile battery).
   Honest anchor (E-a): NO normality claim in any base; no open question
   beyond the consumed layer-4 ones is discharged, no new unproven face cast.
   Dependencies. Stdlib (ZArith, Lia, List) and the single-root closure
   pi_norm_v2_pn_ge3 + pi_norm_linform_ladder + pi_norm_linform_downstream
   + pi_norm_ladder_down2..down4, rebuilt topo (six .v md5s byte-verified).
   References. The push-072 plan document; shared pi-normality canon document
   v8 (md5 684695d9, batch PI-NORM-BREAKTHROUGH); upstream faces of
   pi_norm_ladder_down4.v (layer 4) consumed by name; literals pre-verified
   (python -I, out/preverify_down5.log, 1266 checks ALL_OK).
   Constructivity. Scan-clean: assumption-free, sorry-free, no
   vm_cast_no_check, no Reals, no bare-Prop data statements; statements
   ride Z/nat/bool Set faces with boolean predicates and existential Z
   witnesses; algebra faces end Defined, vm_compute reading faces Qed-sealed
   (canon v8 s14.3), no Print/Compute block (assumption audit: probe file).
   Build. bare rocq compile (Rocq 9.3, opam) -Q <this src> "" in topo order
   pi_norm_v2_pn_ge3, pi_norm_linform_ladder, pi_norm_linform_downstream,
   pi_norm_ladder_down2..down5 ; rocqchk -o -bytecode-compiler yes. *)















Require Import Stdlib.ZArith.ZArith.
From Stdlib Require Import Lia List.
Import ListNotations.
Require Import pi_norm_v2_pn_ge3.
Require Import pi_norm_linform_ladder.
Require Import pi_norm_linform_downstream.
Require Import pi_norm_ladder_down2.
Require Import pi_norm_ladder_down3.
Require Import pi_norm_ladder_down4.

Open Scope Z_scope.

(* ===== *) (* Section 1. Parity helpers (theorem level). *)

(* Triple odd-product chain: the three-witness core of the bite triple
   product below. Next verifiable action: the quadruple chain (cast). *)
Lemma d5_odd_mul_odd3 : forall a b c : Z,
  Z.odd a = true -> Z.odd b = true -> Z.odd c = true ->
  Z.odd (a * b * c) = true.
Proof.
  intros a b c Ha Hb Hc.
  assert (Hab : Z.odd (a * b) = true) by (apply d4_odd_mul_odd; assumption).
  apply d4_odd_mul_odd; assumption.
Defined.

(* Quadruple odd-product chain: the four-witness core of the bite
   quadruple product below. Next verifiable action: none - consumed by
   the deep closure faces; a quintuple chain is castable identically. *)
Lemma d5_odd_mul_odd4 : forall a b c d : Z,
  Z.odd a = true -> Z.odd b = true -> Z.odd c = true -> Z.odd d = true ->
  Z.odd (a * b * c * d) = true.
Proof.
  intros a b c d Ha Hb Hc Hd.
  assert (Hab : Z.odd (a * b) = true) by (apply d4_odd_mul_odd; assumption).
  assert (Habc : Z.odd (a * b * c) = true)
    by (apply d5_odd_mul_odd3; assumption).
  apply d4_odd_mul_odd; assumption.
Defined.

(* ===== *) (* Section 2. The Dodd(2^j)+q(2^j)=2*odd corollary chain (theorem level). *)

(* Bite triple product: three j>=2 bite values multiply to 8*odd - exact
   depth 3. Extends the consumed pair form to the triple tier. Next
   verifiable action: the quadruple tier below (cast). *)
Lemma d5_bite_triple_mul_exact3 : forall j j' j'' : nat,
  (2 <= j)%nat -> (2 <= j')%nat -> (2 <= j'')%nat ->
  exists w : Z,
    (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j))
    * (Dodd (2 ^ Z.of_nat j') + q (2 ^ Z.of_nat j'))
    * (Dodd (2 ^ Z.of_nat j'') + q (2 ^ Z.of_nat j''))
    = 8 * w /\ Z.odd w = true.
Proof.
  intros j j' j'' Hj Hj' Hj''.
  destruct (d3_inner_sum_pow2_two_odd j Hj) as [h1 [E1 O1]].
  destruct (d3_inner_sum_pow2_two_odd j' Hj') as [h2 [E2 O2]].
  destruct (d3_inner_sum_pow2_two_odd j'' Hj'') as [h3 [E3 O3]].
  exists (h1 * h2 * h3). split.
  - rewrite E1, E2, E3. ring.
  - exact (d5_odd_mul_odd3 h1 h2 h3 O1 O2 O3).
Defined.

(* Bite quadruple product: four j>=2 bite values multiply to 16*odd -
   the bite side of the layer-4 deep-closure program item. Next
   verifiable action: none at this tier; the LF-side four-fold product
   is castable by the identical two-witness form riding
   d3_lf_exact_rung_A1B1 four times. *)
Lemma d5_bite_quad_mul_exact4 : forall j1 j2 j3 j4 : nat,
  (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat ->
  exists w : Z,
    (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1))
    * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2))
    * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
    * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4))
    = 16 * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 H1 H2 H3 H4.
  destruct (d3_inner_sum_pow2_two_odd j1 H1) as [h1 [E1 O1]].
  destruct (d3_inner_sum_pow2_two_odd j2 H2) as [h2 [E2 O2]].
  destruct (d3_inner_sum_pow2_two_odd j3 H3) as [h3 [E3 O3]].
  destruct (d3_inner_sum_pow2_two_odd j4 H4) as [h4 [E4 O4]].
  exists (h1 * h2 * h3 * h4). split.
  - rewrite E1, E2, E3, E4. ring.
  - exact (d5_odd_mul_odd4 h1 h2 h3 h4 O1 O2 O3 O4).
Defined.

(* Cross-tier weave: one j>=2 bite value times one j'>=2 LF rung reads
   exactly 2^(j'+5)*odd - the exponent depends only on the LF side
   (the bite contributes its single 2, the LF rung its j'+4). The
   pairing of the two exact-tier engines of layers 3 and 4. Next
   verifiable action: the (4,4) value pin below pins this at one
   coordinate. *)
Lemma d5_bite_lf_cross_exact : forall j j' : nat,
  (2 <= j)%nat -> (2 <= j')%nat ->
  exists w : Z,
    (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j))
    * LF 1 1 (2 ^ Z.of_nat j')
    = 2 ^ Z.of_nat (Nat.add j' 5) * w /\ Z.odd w = true.
Proof.
  intros j j' Hj Hj'.
  destruct (d3_inner_sum_pow2_two_odd j Hj) as [h1 [E1 O1]].
  destruct (d3_lf_exact_rung_A1B1 j' Hj') as [w2 [E2 O2]].
  exists (h1 * w2). split.
  - rewrite E1, E2.
    assert (Hp : 2 ^ Z.of_nat (Nat.add j' 5)
                 = 2 * 2 ^ Z.of_nat (Nat.add j' 4)).
    { replace (Nat.add j' 5) with (S (Nat.add j' 4)) by lia.
      rewrite Nat2Z.inj_succ. rewrite Z.pow_succ_r by lia. reflexivity. }
    rewrite Hp. ring.
  - exact (d4_odd_mul_odd h1 w2 O1 O2).
Defined.

(* Pair sum of two j>=2 bite values: 2*odd plus 2*odd is 4-divisible
   (odd plus odd is even, via the difference face on the negated second
   witness). The parity of the half is NOT pinned - the honest weaker
   face. Next verifiable action: none; the product faces carry the
   exact tiers. *)
Lemma d5_bite_pair_sum_even4 : forall j j' : nat,
  (2 <= j)%nat -> (2 <= j')%nat ->
  exists g : Z,
    (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j))
    + (Dodd (2 ^ Z.of_nat j') + q (2 ^ Z.of_nat j')) = 4 * g.
Proof.
  intros j j' Hj Hj'.
  destruct (d3_inner_sum_pow2_two_odd j Hj) as [h1 [E1 O1]].
  destruct (d3_inner_sum_pow2_two_odd j' Hj') as [h2 [E2 O2]].
  assert (Hneg : Z.odd (- h2) = true) by (rewrite Z.odd_opp; exact O2).
  destruct (d4_odd_diff_even h1 (- h2) O1 Hneg) as [g Hg].
  assert (Hsum : h1 + h2 = 2 * g) by (rewrite <- Hg; ring).
  exists g. rewrite E1, E2.
  replace (2 * h1 + 2 * h2) with (2 * (h1 + h2)) by ring.
  rewrite Hsum. ring.
Defined.

(* ===== *) (* Section 3. The cap-band weave: ring-bite times band tower (theorem level). *)

(* The layer-4 named next action, discharged: a j>=2 bite value times a
   15[16]-cap-band value is 32-divisible. The 15[16] band core is 16*any
   (parity varies with m), so the honest face pins the divisibility,
   NOT an odd core - the exact-tier lifts ride the two subclasses
   below. Next verifiable action: the odd-subclass exact forms (cast). *)
Lemma d5_bite_capband_mul_exact4 : forall (j : nat) (m : Z), (2 <= j)%nat ->
  exists w : Z,
    (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j)) * q (16 * m + 15) = 32 * w.
Proof.
  intros j m Hj.
  destruct (d3_inner_sum_pow2_two_odd j Hj) as [h [E1 O1]].
  assert (H2 : q (16 * m + 15) = 16 * (1920 * m * m + 3751 * m + 1832))
    by (unfold q; ring).
  exists (h * (1920 * m * m + 3751 * m + 1832)).
  rewrite E1, H2. ring.
Defined.

(* Exact lift, first subclass: a j>=2 bite times the odd-half 15[32]
   band (m odd, where q(32m+15) = 32*(3840m^2+3751m+916) with core odd
   exactly on m odd, the layer-4 closed form) reads exactly 64*odd.
   Next verifiable action: the 79[128] subclass below (cast). *)
Lemma d5_bite_band15odd_mul_exact6 : forall (j : nat) (m : Z),
  (2 <= j)%nat -> Z.odd m = true ->
  exists w : Z,
    (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j)) * q (32 * m + 15)
    = 64 * w /\ Z.odd w = true.
Proof.
  intros j m Hj Hm.
  destruct (d3_inner_sum_pow2_two_odd j Hj) as [h [E1 O1]].
  assert (H2 : q (32 * m + 15) = 32 * (3840 * m * m + 3751 * m + 916))
    by (unfold q; ring).
  assert (H3 : Z.odd (3840 * m * m + 3751 * m + 916) = true).
  { destruct (odd_exists_2a1 m Hm) as [m1 Hm1]. rewrite Hm1.
    replace (3840 * (2 * m1 + 1) * (2 * m1 + 1) + 3751 * (2 * m1 + 1) + 916)
      with (2 * (7680 * m1 * m1 + 11431 * m1 + 4253) + 1) by ring.
    apply Z.odd_odd. }
  exists (h * (3840 * m * m + 3751 * m + 916)). split.
  - rewrite E1, H2. ring.
  - exact (d4_odd_mul_odd h (3840 * m * m + 3751 * m + 916) O1 H3).
Defined.

(* Exact lift, second subclass: a j>=2 bite times the odd-half 79[128]
   band (m odd, where q(64m+15) = 64*(7680m^2+3751m+458) with core odd
   exactly on m odd, the layer-4 closed form) reads exactly 128*odd.
   Next verifiable action: band-times-band weave below (cast). *)
Lemma d5_bite_band79_mul_exact7 : forall (j : nat) (m : Z),
  (2 <= j)%nat -> Z.odd m = true ->
  exists w : Z,
    (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j)) * q (64 * m + 15)
    = 128 * w /\ Z.odd w = true.
Proof.
  intros j m Hj Hm.
  destruct (d3_inner_sum_pow2_two_odd j Hj) as [h [E1 O1]].
  assert (H2 : q (64 * m + 15) = 64 * (7680 * m * m + 3751 * m + 458))
    by (unfold q; ring).
  assert (H3 : Z.odd (7680 * m * m + 3751 * m + 458) = true).
  { destruct (odd_exists_2a1 m Hm) as [m1 Hm1]. rewrite Hm1.
    replace (7680 * (2 * m1 + 1) * (2 * m1 + 1) + 3751 * (2 * m1 + 1) + 458)
      with (2 * (15360 * m1 * m1 + 19111 * m1 + 5944) + 1) by ring.
    apply Z.odd_odd. }
  exists (h * (7680 * m * m + 3751 * m + 458)). split.
  - rewrite E1, H2. ring.
  - exact (d4_odd_mul_odd h (7680 * m * m + 3751 * m + 458) O1 H3).
Defined.

(* Band-times-band weave: the odd-half 15[32] band times a 3[8] band
   reads exactly 128*odd (32*odd times 4*odd). Next verifiable action:
   none; the 15[16]-cap band times 3[8] is castable but carries only
   64-divisibility (the cap core parity varies), no odd core. *)
Lemma d5_band15odd_band3mod8_mul_exact7 : forall m m' : Z,
  Z.odd m = true ->
  exists w : Z,
    q (32 * m + 15) * q (8 * m' + 3) = 128 * w /\ Z.odd w = true.
Proof.
  intros m m' Hm.
  assert (H1 : q (32 * m + 15) = 32 * (3840 * m * m + 3751 * m + 916))
    by (unfold q; ring).
  assert (H3 : Z.odd (3840 * m * m + 3751 * m + 916) = true).
  { destruct (odd_exists_2a1 m Hm) as [m1 Hm1]. rewrite Hm1.
    replace (3840 * (2 * m1 + 1) * (2 * m1 + 1) + 3751 * (2 * m1 + 1) + 916)
      with (2 * (7680 * m1 * m1 + 11431 * m1 + 4253) + 1) by ring.
    apply Z.odd_odd. }
  assert (H2 : q (8 * m' + 3) = 4 * (1920 * m' * m' + 1742 * m' + 395))
    by (unfold q; ring).
  assert (H4 : Z.odd (1920 * m' * m' + 1742 * m' + 395) = true).
  { replace (1920 * m' * m' + 1742 * m' + 395)
      with (2 * (960 * m' * m' + 871 * m' + 197) + 1) by ring.
    apply Z.odd_odd. }
  exists ((3840 * m * m + 3751 * m + 916)
          * (1920 * m' * m' + 1742 * m' + 395)). split.
  - rewrite H1, H2. ring.
  - exact (d4_odd_mul_odd (3840 * m * m + 3751 * m + 916)
             (1920 * m' * m' + 1742 * m' + 395) H3 H4).
Defined.

(* ===== *) (* Section 4. mod-32 five-band corollary coverage (theorem level, one Qed battery). *)

(* Uniform cap-5 mod-32 five-band profile: the five mod-32 residue
   families q(2m), q(4m+1), q(8m+3), q(16m+7), q(32m+15) read
   [0,1,2,3,5] at the common cap 5. The fourth band reads its exact
   tier by cap stability; the fifth reads AT the cap (the 15[32] core
   parity varies with m, so cap 5 saturates it uniformly - the cap-4
   mod-16 profile's fifth band behavior one level deeper). Next
   verifiable action: the uniform subclass faces below advance the
   15[32] family past the cap. *)
Lemma d5_band32_cap5_profile : forall m : Z,
  v2d 5%nat (q (2 * m)) = 0%nat /\
  v2d 5%nat (q (4 * m + 1)) = 1%nat /\
  v2d 5%nat (q (8 * m + 3)) = 2%nat /\
  v2d 5%nat (q (16 * m + 7)) = 3%nat /\
  v2d 5%nat (q (32 * m + 15)) = 5%nat.
Proof.
  intro m. repeat split.
  - cbn [v2d]. rewrite q_2u_odd. reflexivity.
  - replace (q (4 * m + 1)) with (2 * (960 * m * m + 782 * m + 159))
      by (unfold q; ring).
    apply (d4_v2d_exact_stable 5%nat 1%nat 2%Z (960 * m * m + 782 * m + 159));
      [lia | reflexivity | ].
    replace (960 * m * m + 782 * m + 159)
      with (2 * (480 * m * m + 391 * m + 79) + 1) by ring.
    apply Z.odd_odd.
  - replace (q (8 * m + 3)) with (4 * (1920 * m * m + 1742 * m + 395))
      by (unfold q; ring).
    apply (d4_v2d_exact_stable 5%nat 2%nat 4%Z (1920 * m * m + 1742 * m + 395));
      [lia | reflexivity | ].
    replace (1920 * m * m + 1742 * m + 395)
      with (2 * (960 * m * m + 871 * m + 197) + 1) by ring.
    apply Z.odd_odd.
  - replace (q (16 * m + 7)) with (8 * (3840 * m * m + 3662 * m + 873))
      by (unfold q; ring).
    apply (d4_v2d_exact_stable 5%nat 3%nat 8%Z (3840 * m * m + 3662 * m + 873));
      [lia | reflexivity | ].
    replace (3840 * m * m + 3662 * m + 873)
      with (2 * (1920 * m * m + 1831 * m + 436) + 1) by ring.
    apply Z.odd_odd.
  - replace (q (32 * m + 15)) with (32 * (3840 * m * m + 3751 * m + 916))
      by (unfold q; ring).
    apply (v2d_cap_pow2g 5%nat 32%Z (3840 * m * m + 3751 * m + 916)).
    reflexivity.
Defined.

(* The 31[32] uniform face restated in mod-32 form (consumed by name
   from the layer-4 split, whose parity premise is vacuous on this
   class). Next verifiable action: none - consumed. *)
Lemma d5_band31mod32_cap5_uniform4 : forall m : Z,
  v2d 5%nat (q (32 * m + 31)) = 4%nat.
Proof.
  intro m. pose proof (d4_band15_split_31mod32_exact4 m) as H.
  replace (16 * (2 * m + 1) + 15) with (32 * m + 31) in H by ring.
  exact H.
Defined.

(* Uniform 47[64] closed form: q(64m+47) = 32*(15360m^2+22862m+8507)
   with core odd on EVERY m (mod 2 the core is 1), so the 47[64] class
   reads exact 5 uniformly - the m-odd premise of the layer-4
   15[32] split absorbed by the finer congruence class. This advances
   the 15[32] family one level on its odd half, now premise-free.
   Next verifiable action: the 79[128] face below (cast). *)
Lemma d5_band47mod64_uniform5 : forall m : Z,
  v2d 6%nat (q (64 * m + 47)) = 5%nat.
Proof.
  intro m.
  replace (q (64 * m + 47)) with (32 * (15360 * m * m + 22862 * m + 8507))
    by (unfold q; ring).
  apply (v2d_exact_powg 5%nat 32%Z (15360 * m * m + 22862 * m + 8507));
    [reflexivity | ].
  replace (15360 * m * m + 22862 * m + 8507)
    with (2 * (7680 * m * m + 11431 * m + 4253) + 1) by ring.
  apply Z.odd_odd.
Defined.

(* Uniform 79[128] closed form: q(128m+79) = 64*(30720m^2+38222m+11889)
   with core odd on EVERY m, so the 79[128] class reads exact 6
   uniformly - the layer-4 79[128] face lifted to all m. Next
   verifiable action: probe the bare 15[64] walk (readings 7 at 15,
   9 at 143) with python -I toward a uniform depth formula; the two
   uniform faces above are the theorem-level rungs of that walk. *)
Lemma d5_band79mod128_uniform6 : forall m : Z,
  v2d 7%nat (q (128 * m + 79)) = 6%nat.
Proof.
  intro m.
  replace (q (128 * m + 79)) with (64 * (30720 * m * m + 38222 * m + 11889))
    by (unfold q; ring).
  apply (v2d_exact_powg 6%nat 64%Z (30720 * m * m + 38222 * m + 11889));
    [reflexivity | ].
  replace (30720 * m * m + 38222 * m + 11889)
    with (2 * (15360 * m * m + 19111 * m + 5944) + 1) by ring.
  apply Z.odd_odd.
Defined.

(* Cap-9 deep pins of the 15[16] band walk: the depths read 7/5/6/5/9
   at n = 15/47/79/111/143 ALREADY AT CAP 9 (the layer-4 pins rode cap
   12; cap 9 is the exact window - the maximum reading 9 sits exactly
   at it). The 47/111 (47[64]) and 79 (79[128]) spots are now theorem-
   covered above; the bare 15[64] members 15 and 143 stay on the open
   even-half walk (7 and 9, non-uniform). Qed-sealed (pilot reading
   level). Next verifiable action: python -I probe of the 15[2^t]
   even-half subclass recursion toward a uniform depth formula. *)
Lemma d5_band15_deep_cap9_pins :
  v2d 9%nat (q 15) = 7%nat /\ v2d 9%nat (q 47) = 5%nat /\
  v2d 9%nat (q 79) = 6%nat /\ v2d 9%nat (q 111) = 5%nat /\
  v2d 9%nat (q 143) = 9%nat.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ===== *) (* Section 5. The doubling walk: uniform cap and the j = 13..20
   window (theorem level, one Qed battery). *)

(* Uniform-cap doubling theorem: for EVERY j >= 2 and EVERY cap K with
   j+4 <= K the doubled rung value LF(1,1,2^j) reads exactly j+4. This
   subsumes the layer-4 j<=12/cap-16 window and covers the layer-4
   named j>=13 program window in one face. Next verifiable action: the
   j = 13..20 window corollary and battery below (cast). *)
Lemma d5_doubling_exact_uniform_cap : forall j K : nat,
  (2 <= j)%nat -> (Nat.add j 4 <= K)%nat ->
  v2d K (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4.
Proof.
  intros j K Hj HK.
  destruct (d3_lf_exact_rung_A1B1 j Hj) as [w [Ew Ow]].
  rewrite Ew.
  apply (d4_v2d_exact_stable K (Nat.add j 4)%nat
           (2 ^ Z.of_nat (Nat.add j 4))%Z w);
    [exact HK | reflexivity | exact Ow].
Defined.

(* The layer-4 named j = 13..20 window at cap 24: every rung in the
   window reads exactly j+4 (cap-stability consumption of the uniform
   theorem; zero slack, theorem level). Next verifiable action: the
   cap-24 profile battery below pins the eight window values. *)
Lemma d5_doubling_exact_j13_j20 : forall j : nat,
  (13 <= j)%nat -> (j <= 20)%nat ->
  v2d 24%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4.
Proof.
  intros j Hj13 Hj20.
  apply (d5_doubling_exact_uniform_cap j 24%nat); [lia | lia].
Defined.

(* Cap-24 profile battery over the j = 13..20 window: the eight rungs
   read [17,18,19,20,21,22,23,24]. Qed-sealed (pilot reading level).
   Next verifiable action: none - the uniform theorem already covers
   the whole family; the battery pins the window values. *)
Lemma d5_doubling_profile_cap24_j13_j20 :
  map (fun j => v2d 24%nat (LF 1 1 (2 ^ Z.of_nat j))) (seq 13 8)
  = (17::18::19::20::21::22::23::24::nil)%nat.
Proof. vm_compute. reflexivity. Qed.

(* ===== *) (* Section 6. Cross-tier value pin (pilot reading level, Qed-sealed). *)

(* The cross-tier weave pinned at (j, j') = (4, 4): bite(2^4) = 2*odd
   with odd half 18983655, LF(1,1,16) = 4859815680 = 8*16*bite(2^4)
   (the master identity lf_master machine-re-confirmed at n = 16,
   agreeing first-hand with the layer-4 stop-battery h4 = 9491827:
   512*9491827+256 = 4859815680), and the product reads exactly
   512*odd with odd core 360379157159025 = 18983655^2. Qed-sealed. *)
Lemma d5_bite_lf_cross_value_16_16 :
  (Dodd 16 + q 16) * LF 1 1 16 = 512 * 360379157159025 /\
  Z.odd 360379157159025 = true /\
  LF 1 1 16 = 8 * 16 * (Dodd 16 + q 16) /\
  (Dodd 16 + q 16) = 2 * 18983655.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ===== *) (* Section 7. One-face summary of the fifth consumption layer (theorem level). *)

(* One-face summary: every conjunct is machine-proven above or consumed
   from layer 4 by name. *)
Theorem d5_summary :
  ((forall j j' j'' : nat, (2 <= j)%nat -> (2 <= j')%nat -> (2 <= j'')%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j))
        * (Dodd (2 ^ Z.of_nat j') + q (2 ^ Z.of_nat j'))
        * (Dodd (2 ^ Z.of_nat j'') + q (2 ^ Z.of_nat j''))
        = 8 * w /\ Z.odd w = true) /\
   (forall j j' : nat, (2 <= j)%nat -> (2 <= j')%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 5) * w /\ Z.odd w = true) /\
   (forall j j' : nat, (2 <= j)%nat -> (2 <= j')%nat ->
      exists g : Z,
        (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j))
        + (Dodd (2 ^ Z.of_nat j') + q (2 ^ Z.of_nat j')) = 4 * g) /\
   (forall (j : nat) (m : Z), (2 <= j)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j)) * q (16 * m + 15)
        = 32 * w) /\
   (forall (j : nat) (m : Z), (2 <= j)%nat -> Z.odd m = true ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j)) * q (32 * m + 15)
        = 64 * w /\ Z.odd w = true) /\
   (forall (j : nat) (m : Z), (2 <= j)%nat -> Z.odd m = true ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j)) * q (64 * m + 15)
        = 128 * w /\ Z.odd w = true) /\
   (forall m m' : Z, Z.odd m = true ->
      exists w : Z,
        q (32 * m + 15) * q (8 * m' + 3) = 128 * w /\ Z.odd w = true) /\
   (forall m : Z, v2d 6%nat (q (64 * m + 47)) = 5%nat) /\
   (forall m : Z, v2d 7%nat (q (128 * m + 79)) = 6%nat) /\
   (forall m : Z, v2d 5%nat (q (32 * m + 31)) = 4%nat) /\
   (forall m : Z,
      v2d 5%nat (q (2 * m)) = 0%nat /\ v2d 5%nat (q (4 * m + 1)) = 1%nat /\
      v2d 5%nat (q (8 * m + 3)) = 2%nat /\ v2d 5%nat (q (16 * m + 7)) = 3%nat /\
      v2d 5%nat (q (32 * m + 15)) = 5%nat) /\
   (forall j K : nat, (2 <= j)%nat -> (Nat.add j 4 <= K)%nat ->
      v2d K (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
   (forall j : nat, (13 <= j)%nat -> (j <= 20)%nat ->
      v2d 24%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4)).
Proof.
  split; [intros j j' j'' H1 H2 H3;
          apply (d5_bite_triple_mul_exact3 j j' j'' H1 H2 H3)|].
  split; [intros j j' H1 H2; apply (d5_bite_lf_cross_exact j j' H1 H2)|].
  split; [intros j j' H1 H2; apply (d5_bite_pair_sum_even4 j j' H1 H2)|].
  split; [intros j m H1; apply (d5_bite_capband_mul_exact4 j m H1)|].
  split; [intros j m H1 H2; apply (d5_bite_band15odd_mul_exact6 j m H1 H2)|].
  split; [intros j m H1 H2; apply (d5_bite_band79_mul_exact7 j m H1 H2)|].
  split; [intros m m' H1; apply (d5_band15odd_band3mod8_mul_exact7 m m' H1)|].
  split; [exact d5_band47mod64_uniform5|].
  split; [exact d5_band79mod128_uniform6|].
  split; [exact d5_band31mod32_cap5_uniform4|].
  split; [exact d5_band32_cap5_profile|].
  split; [exact d5_doubling_exact_uniform_cap|].
  exact d5_doubling_exact_j13_j20.
Defined.

(* ===== *) (* Section 8. Residual bookkeeping (E-a anchor, the honest close). *)

(* What this module does NOT deliver: any digit face of the +-1 gate
   family, and any claim about the normality of pi. The conditional
   bridge through bbp16_pending_face (gap GAP-13a, the open
   level-5 Bailey-Crandall wall) is not built, so the valuation layer
   delivered here stays valuation only.
   Layering ledger:
   - THEOREM level (proven faces): d5_odd_mul_odd3, d5_odd_mul_odd4,
     d5_bite_triple_mul_exact3, d5_bite_quad_mul_exact4,
     d5_bite_lf_cross_exact, d5_bite_pair_sum_even4,
     d5_bite_capband_mul_exact4, d5_bite_band15odd_mul_exact6,
     d5_bite_band79_mul_exact7, d5_band15odd_band3mod8_mul_exact7,
     d5_band32_cap5_profile, d5_band31mod32_cap5_uniform4,
     d5_band47mod64_uniform5, d5_band79mod128_uniform6,
     d5_doubling_exact_uniform_cap, d5_doubling_exact_j13_j20,
     d5_summary.
   - PILOT READING level (pinned per-coordinate machine readings,
     Qed-sealed): d5_band15_deep_cap9_pins,
     d5_doubling_profile_cap24_j13_j20, d5_bite_lf_cross_value_16_16.
   - OPEN-QUESTION level (comment only, never a statement face): none cast.
     The 15[2^t] even-half walk beyond the consumed faces stays open:
     the bare 15[64] members read 7 (at 15) and 9 (at 143), non-uniform,
     and no uniform depth formula is claimed. Next verifiable action:
     probe the 15[2^t] even-half subclass recursion with python -I.
   - PROGRAM level (direction, not a claim): remaining directions are
     the quintuple bite iteration and the LF-side four-fold product
     exactness face (2^(j+j'+j''+j'''+16)*odd, identical two-witness
     form riding d3_lf_exact_rung_A1B1 four times), both pure
     two-witness algebra with no new upstream dependency. Next
     verifiable action: cast the LF four-fold face by the
     d5_bite_quad_mul_exact4 form.
   Zero normality language anywhere; no open question is discharged beyond
   the consumed ones, lifted, or claimed as a face. *)
