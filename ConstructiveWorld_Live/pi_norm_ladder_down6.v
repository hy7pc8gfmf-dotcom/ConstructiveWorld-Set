(* Mission. pi_norm_ladder_down6 module (pi-normality breakthrough campaign,
   seat ln2-down6, ticket math-ladder-down6-w073): the sixth consumption
   layer; consumes the layer-5 faces by name and discharges the layer-5
   program-level next actions. Five face classes: (1) the quintuple
   odd-product helper; (2) the LF-side four-fold product exactness face
   LF(1,1,2^j1)*..*LF(1,1,2^j4) = 2^(sum+16)*odd; (3) the quintuple bite
   iteration (five bite values, exactly 32*odd); (4) the cross-tier weave:
   two bites times one rung reads 2^(j'+6)*odd, three bites times one rung
   reads 2^(j'+7)*odd; (5) the j = 13..24 doubling window at cap 28 with
   the cap-28 battery [17..28], and the bare 15[128] dichotomy: the closed
   form q(128m+15) splits the class at cap 8 into 7 on even m, 8 on odd m.
   Honest anchor (E-a): NO normality claim in any base; no open question
   beyond the consumed layer-5 ones is discharged; no new unproven statement
   face is cast; theorems vs PILOT READING batteries (Qed-sealed).
   Dependencies. Stdlib (ZArith, Lia, List) and the single-root closure
   pi_norm_v2_pn_ge3 + pi_norm_linform_ladder + pi_norm_linform_downstream
   + pi_norm_ladder_down2..down5 (seven-module closure, md5-verified).
   References. Work order push-073, seat ln2-down6 (ticket
   math-ladder-down6-w073); shared canon SHARED-PI-NORM-v8.md (md5 684695d9,
   batch PI-NORM-BREAKTHROUGH); upstream face pi_norm_ladder_down5.v (seat
   ln2-down5, layer 5); literals pre-verified (python -I,
   out/preverify_down6.log, 213 ALL_OK; probes out/probe-15-2t.log).
   Constructivity. scan-clean: assumption-free, sorry-free, no
   vm_cast_no_check, no Reals, no bare-Prop data statements; statements
   ride Z/nat/bool Set faces with boolean predicates and existential Z
   witnesses; algebra faces end in Defined; vm_compute faces Qed-sealed
   (canon v8 s14.3); no Print or Compute block.
   Build. bare rocq compile (Rocq 9.3, opam) -Q <this src> "" over the topo
   order pi_norm_v2_pn_ge3 + pi_norm_linform_ladder + pi_norm_linform_downstream
   + pi_norm_ladder_down2..6 ; then rocqchk -o -bytecode-compiler yes. *)











Require Import Stdlib.ZArith.ZArith.
From Stdlib Require Import Lia List.
Import ListNotations.
Require Import pi_norm_v2_pn_ge3.
Require Import pi_norm_linform_ladder.
Require Import pi_norm_linform_downstream.
Require Import pi_norm_ladder_down2.
Require Import pi_norm_ladder_down3.
Require Import pi_norm_ladder_down4.
Require Import pi_norm_ladder_down5.

Open Scope Z_scope.

(* ===== *) (* Section 1. The quintuple odd-product helper (theorem level). *)

(* Quintuple odd-product chain: the five-witness core of the quintuple
   bite product below. Next verifiable action: none - consumed by the
   quintuple iteration; a six-fold chain is castable identically. *)
Lemma d6_odd_mul_odd5 : forall a b c d e : Z,
  Z.odd a = true -> Z.odd b = true -> Z.odd c = true ->
  Z.odd d = true -> Z.odd e = true ->
  Z.odd (a * b * c * d * e) = true.
Proof.
  intros a b c d e Ha Hb Hc Hd He.
  assert (H4 : Z.odd (a * b * c * d) = true)
    by (apply d5_odd_mul_odd4; assumption).
  apply d4_odd_mul_odd; assumption.
Defined.

(* ===== *) (* Section 2. The LF-side four-fold product exactness face (theorem level). *)

(* Rung-power product helper: four rung powers 2^(j+4) collapse into the
   single power of the summed exponent plus 16. Next verifiable action:
   none - consumed by the four-fold face below; a five-fold form is
   castable identically. *)
Lemma d6_pow_rung_mul4 : forall j1 j2 j3 j4 : nat,
  2 ^ Z.of_nat (Nat.add j1 4) * 2 ^ Z.of_nat (Nat.add j2 4)
  * 2 ^ Z.of_nat (Nat.add j3 4) * 2 ^ Z.of_nat (Nat.add j4 4)
  = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) 16).
Proof.
  intros j1 j2 j3 j4.
  assert (Hr : forall j : nat,
             2 ^ Z.of_nat (Nat.add j 4) = 2 ^ Z.of_nat j * 16).
  { intro j. replace (Nat.add j 4) with (j + 4)%nat by lia.
    rewrite Nat2Z.inj_add. rewrite Z.pow_add_r by lia.
    replace (2 ^ Z.of_nat 4) with 16%Z by reflexivity. reflexivity. }
  rewrite (Hr j1), (Hr j2), (Hr j3), (Hr j4).
  replace (Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) 16))
    with (Z.of_nat j1 + Z.of_nat j2 + Z.of_nat j3 + Z.of_nat j4 + 16) by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_add_r by lia.
  replace (2 ^ 16%Z) with 65536%Z by reflexivity.
  ring.
Defined.

(* LF four-fold product exactness: four LF(1,1,2^j) rungs with j >= 2
   multiply to 2^(j1+j2+j3+j4+16)*odd - exact, zero slack. This discharges
   the layer-5 program item (the LF-side four-fold product face), the
   four-witness twin of the layer-5 bite quadruple 16*odd. Next
   verifiable action: a five-fold LF face is castable identically
   (exponent sum + 20); the quintuple bite iteration below is the bite
   side. *)
Lemma d6_lf_quad_mul_exact4 : forall j1 j2 j3 j4 : nat,
  (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat ->
  exists w : Z,
    LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2)
    * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
    = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) 16)
      * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 H1 H2 H3 H4.
  destruct (d3_lf_exact_rung_A1B1 j1 H1) as [w1 [E1 O1]].
  destruct (d3_lf_exact_rung_A1B1 j2 H2) as [w2 [E2 O2]].
  destruct (d3_lf_exact_rung_A1B1 j3 H3) as [w3 [E3 O3]].
  destruct (d3_lf_exact_rung_A1B1 j4 H4) as [w4 [E4 O4]].
  exists (w1 * w2 * w3 * w4). split.
  - rewrite E1, E2, E3, E4.
    assert (Hgen : forall A B C D x1 x2 x3 x4 : Z,
               A * x1 * (B * x2) * (C * x3) * (D * x4)
               = A * B * C * D * (x1 * x2 * x3 * x4))
      by (intros; ring).
    rewrite (Hgen (2 ^ Z.of_nat (Nat.add j1 4))
                  (2 ^ Z.of_nat (Nat.add j2 4))
                  (2 ^ Z.of_nat (Nat.add j3 4))
                  (2 ^ Z.of_nat (Nat.add j4 4)) w1 w2 w3 w4).
    rewrite d6_pow_rung_mul4. ring.
  - exact (d5_odd_mul_odd4 w1 w2 w3 w4 O1 O2 O3 O4).
Defined.

(* ===== *) (* Section 3. The quintuple bite iteration (theorem level). *)

(* Bite quintuple product: five j>=2 bite values multiply to 32*odd -
   the next link of the corollary chain triple 8*odd (layer 5), quadruple
   16*odd (layer 5). This discharges the layer-5 program item (the
   quintuple bite iteration). Next verifiable action: none at this tier;
   the LF-side five-fold face is castable by the identical form riding
   d3_lf_exact_rung_A1B1 five times. *)
Lemma d6_bite_quint_mul_exact5 : forall j1 j2 j3 j4 j5 : nat,
  (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat ->
  (2 <= j5)%nat ->
  exists w : Z,
    (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1))
    * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2))
    * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
    * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4))
    * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5))
    = 32 * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 H1 H2 H3 H4 H5.
  destruct (d3_inner_sum_pow2_two_odd j1 H1) as [h1 [E1 O1]].
  destruct (d3_inner_sum_pow2_two_odd j2 H2) as [h2 [E2 O2]].
  destruct (d3_inner_sum_pow2_two_odd j3 H3) as [h3 [E3 O3]].
  destruct (d3_inner_sum_pow2_two_odd j4 H4) as [h4 [E4 O4]].
  destruct (d3_inner_sum_pow2_two_odd j5 H5) as [h5 [E5 O5]].
  exists (h1 * h2 * h3 * h4 * h5). split.
  - rewrite E1, E2, E3, E4, E5. ring.
  - exact (d6_odd_mul_odd5 h1 h2 h3 h4 h5 O1 O2 O3 O4 O5).
Defined.

(* ===== *) (* Section 4. The cross-tier weave family (theorem level). *)

(* Family face, first member: TWO j>=2 bite values times ONE j'>=2 LF
   rung read exactly 2^(j'+6)*odd - the exponent depends only on the LF
   side plus the number of bite factors (each bite contributes its single
   2). The next member of the family whose one-bite member
   bite * LF = 2^(j'+5)*odd is layer 5. Next verifiable action: the
   three-bite member below (cast). *)
Lemma d6_bite2_lf_cross_exact : forall j j' j'' : nat,
  (2 <= j)%nat -> (2 <= j')%nat -> (2 <= j'')%nat ->
  exists w : Z,
    (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j))
    * (Dodd (2 ^ Z.of_nat j'') + q (2 ^ Z.of_nat j''))
    * LF 1 1 (2 ^ Z.of_nat j')
    = 2 ^ Z.of_nat (Nat.add j' 6) * w /\ Z.odd w = true.
Proof.
  intros j j' j'' Hj Hj' Hj''.
  destruct (d3_inner_sum_pow2_two_odd j Hj) as [h1 [E1 O1]].
  destruct (d3_inner_sum_pow2_two_odd j'' Hj'') as [h3 [E3 O3]].
  destruct (d3_lf_exact_rung_A1B1 j' Hj') as [w2 [E2 O2]].
  exists (h1 * h3 * w2). split.
  - rewrite E1, E3, E2.
    assert (Hp6 : 2 ^ Z.of_nat (Nat.add j' 6)
                 = 2 * 2 ^ Z.of_nat (Nat.add j' 5)).
    { replace (Nat.add j' 6) with (S (Nat.add j' 5)) by lia.
      rewrite Nat2Z.inj_succ. rewrite Z.pow_succ_r by lia. reflexivity. }
    assert (Hp5 : 2 ^ Z.of_nat (Nat.add j' 5)
                 = 2 * 2 ^ Z.of_nat (Nat.add j' 4)).
    { replace (Nat.add j' 5) with (S (Nat.add j' 4)) by lia.
      rewrite Nat2Z.inj_succ. rewrite Z.pow_succ_r by lia. reflexivity. }
    rewrite Hp6, Hp5. ring.
  - exact (d5_odd_mul_odd3 h1 h3 w2 O1 O3 O2).
Defined.

(* Family face, second member: THREE j>=2 bite values times ONE j'>=2 LF
   rung read exactly 2^(j'+7)*odd. The family statement (n bites times
   one LF rung reads 2^(j'+4+n)*odd for every n) stays a direction at
   comment level; the members n = 1 (layer 5), n = 2 and n = 3 are
   theorem faces. Next verifiable action: a general-n form needs a
   recursive statement over a bite list - a layer-7 candidate. *)
Lemma d6_bite3_lf_cross_exact : forall j j' j'' jx : nat,
  (2 <= j)%nat -> (2 <= j')%nat -> (2 <= j'')%nat -> (2 <= jx)%nat ->
  exists w : Z,
    (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j))
    * (Dodd (2 ^ Z.of_nat j'') + q (2 ^ Z.of_nat j''))
    * (Dodd (2 ^ Z.of_nat jx) + q (2 ^ Z.of_nat jx))
    * LF 1 1 (2 ^ Z.of_nat j')
    = 2 ^ Z.of_nat (Nat.add j' 7) * w /\ Z.odd w = true.
Proof.
  intros j j' j'' jx Hj Hj' Hj'' Hjx.
  destruct (d3_inner_sum_pow2_two_odd j Hj) as [h1 [E1 O1]].
  destruct (d3_inner_sum_pow2_two_odd j'' Hj'') as [h3 [E3 O3]].
  destruct (d3_inner_sum_pow2_two_odd jx Hjx) as [h7 [E7 O7]].
  destruct (d3_lf_exact_rung_A1B1 j' Hj') as [w2 [E2 O2]].
  exists (h1 * h3 * h7 * w2). split.
  - rewrite E1, E3, E7, E2.
    assert (Hp7 : 2 ^ Z.of_nat (Nat.add j' 7)
                 = 2 * 2 ^ Z.of_nat (Nat.add j' 6)).
    { replace (Nat.add j' 7) with (S (Nat.add j' 6)) by lia.
      rewrite Nat2Z.inj_succ. rewrite Z.pow_succ_r by lia. reflexivity. }
    assert (Hp6 : 2 ^ Z.of_nat (Nat.add j' 6)
                 = 2 * 2 ^ Z.of_nat (Nat.add j' 5)).
    { replace (Nat.add j' 6) with (S (Nat.add j' 5)) by lia.
      rewrite Nat2Z.inj_succ. rewrite Z.pow_succ_r by lia. reflexivity. }
    assert (Hp5 : 2 ^ Z.of_nat (Nat.add j' 5)
                 = 2 * 2 ^ Z.of_nat (Nat.add j' 4)).
    { replace (Nat.add j' 5) with (S (Nat.add j' 4)) by lia.
      rewrite Nat2Z.inj_succ. rewrite Z.pow_succ_r by lia. reflexivity. }
    rewrite Hp7, Hp6, Hp5. ring.
  - exact (d5_odd_mul_odd4 h1 h3 h7 w2 O1 O3 O7 O2).
Defined.

(* ===== *) (* Section 5. The doubling walk: the j = 13..24 window (theorem level, one Qed
   battery). *)

(* The layer-5 named window extended: j = 13..24 at cap 28. Every rung in
   the window reads exactly j+4 (cap-stability consumption of the
   layer-5 uniform-cap theorem, which already covers all j >= 2; the
   window corollary pins the named range the work order names). Next
   verifiable action: the cap-28 battery below pins the twelve window
   values. *)
Lemma d6_doubling_exact_j13_j24 : forall j : nat,
  (13 <= j)%nat -> (j <= 24)%nat ->
  v2d 28%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4.
Proof.
  intros j Hj13 Hj24.
  apply (d5_doubling_exact_uniform_cap j 28%nat); [lia | lia].
Defined.

(* Cap-28 battery over the j = 13..24 window: the twelve rungs read
   [17,18,19,20,21,22,23,24,25,26,27,28] (the head j=13 lands exactly on
   the window floor 17, the tail j=24 sits exactly AT the cap 28).
   Qed-sealed (pilot reading level). Next verifiable action: none - the
   uniform theorem already covers the whole family; the battery pins the
   window values. *)
Lemma d6_doubling_profile_cap28_j13_j24 :
  map (fun j => v2d 28%nat (LF 1 1 (2 ^ Z.of_nat j))) (seq 13 12)
  = (17::18::19::20::21::22::23::24::25::26::27::28::nil)%nat.
Proof. vm_compute; reflexivity. Qed.

(* ===== *) (* Section 6. The bare 15[128] even-half dichotomy (theorem level, one Qed battery). *)

(* The layer-5 open walk made theorem contact: the bare 15[128] class
   (members n = 128*m + 15, the branch whose members 15 and 143 the
   layer-5 deep pins read 7 and 9) carries the exact closed form
   q(128m+15) = 128*(15360m^2+3751m+229), machine-checked as a ring
   identity. Next verifiable action: the parity dichotomy of the core
   below (cast). *)
Lemma d6_bare15_128_split : forall m : Z,
  q (128 * m + 15) = 128 * (15360 * m * m + 3751 * m + 229).
Proof.
  intro m. unfold q. ring.
Defined.

(* Core parity, odd half: on m odd the core is even (a 2g witness). This
   is the machine face of the probe direction: the non-uniform readings
   of the layer-5 pins (7 at m=0, 9 at m=1) come from the m parity of
   the core. Next verifiable action: the even half below (cast). *)
Lemma d6_bare15_128_core_even_on_odd_m : forall m : Z,
  Z.odd m = true -> exists g : Z,
    15360 * m * m + 3751 * m + 229 = 2 * g.
Proof.
  intros m Hm. destruct (odd_exists_2a1 m Hm) as [a Ha]. rewrite Ha.
  exists (30720 * a * a + 34471 * a + 9670). ring.
Defined.

(* Core parity, even half: on m even the core is odd (a 2c+1 witness),
   rebuilt on the registered Z.div2_odd decomposition. Next verifiable
   action: the two exact/cap readings below consume both halves (cast). *)
Lemma d6_bare15_128_core_odd_on_even_m : forall m : Z,
  Z.odd m = false -> exists c : Z,
    15360 * m * m + 3751 * m + 229 = 2 * c + 1.
Proof.
  intros m Hm.
  pose proof (Z.div2_odd m) as H. rewrite Hm in H. cbn [Z.b2z] in H.
  set (d := Z.div2 m) in *.
  assert (Hmeq : m = 2 * d) by (rewrite H; ring).
  exists (30720 * d * d + 3751 * d + 114).
  rewrite Hmeq. ring.
Defined.

(* Even-m half reads EXACTLY 7: on m even the core is odd, so
   v2d 8 (q(128m+15)) = 7 (one level past the 2^7 exact tier, cap
   stability). The machine theorem behind the probe reading 7 at m = 0.
   Next verifiable action: the odd-m cap face below (cast). *)
Lemma d6_bare15_128_even_m_exact7 : forall m : Z,
  Z.odd m = false -> v2d 8%nat (q (128 * m + 15)) = 7%nat.
Proof.
  intros m Hm.
  replace (q (128 * m + 15)) with (128 * (15360 * m * m + 3751 * m + 229))
    by (unfold q; ring).
  destruct (d6_bare15_128_core_odd_on_even_m m Hm) as [c Hc].
  rewrite Hc.
  apply (v2d_exact_powg 7%nat 128%Z (2 * c + 1));
    [reflexivity | apply Z.odd_odd].
Defined.

(* Odd-m half reads AT the cap 8: on m odd the core is even, so
   q(128m+15) = 256*g is 2^8-divisible and the bounded tower saturates
   its cap. Deeper odd-m readings (9/10/12 in the probe window) live
   past this cap - the exact per-member depth formula stays OPEN. Next
   verifiable action: probe v2(30720a^2+34471a+9670) toward the odd-m
   depth formula (python -I, layer-7 candidate). *)
Lemma d6_bare15_128_odd_m_cap8 : forall m : Z,
  Z.odd m = true -> v2d 8%nat (q (128 * m + 15)) = 8%nat.
Proof.
  intros m Hm.
  replace (q (128 * m + 15)) with (128 * (15360 * m * m + 3751 * m + 229))
    by (unfold q; ring).
  destruct (d6_bare15_128_core_even_on_odd_m m Hm) as [g Hg].
  rewrite Hg. replace (128 * (2 * g)) with (256 * g) by ring.
  apply (v2d_cap_pow2g 8%nat 256%Z g). reflexivity.
Defined.

(* Cap-12 deep pins of the bare 15[128] walk: the depths read
   7/9/7/8/7/10 at m = 0..5 (n = 15/143/271/399/527/655), reproducing
   the layer-5 registered non-uniformity (7 at 15, 9 at 143) one tier
   deeper and extending it: odd m walks 9/8/10 while even m stays
   exactly 7. Qed-sealed (pilot reading level). Next verifiable action:
   the odd-m depth formula probe named above. *)
Lemma d6_bare15_128_deep_pins :
  v2d 12%nat (q 15) = 7%nat /\ v2d 12%nat (q 143) = 9%nat /\
  v2d 12%nat (q 271) = 7%nat /\ v2d 12%nat (q 399) = 8%nat /\
  v2d 12%nat (q 527) = 7%nat /\ v2d 12%nat (q 655) = 10%nat.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ===== *) (* Section 7. Cross-tier value pins (pilot reading level, Qed-sealed). *)

(* The quintuple iteration pinned at j = 2 five times: bite(2^2) = 2*odd
   with odd half 105681, and the fifth power reads exactly 32*odd with
   odd core 105681^5. Qed-sealed. Next verifiable action: none - the
   exact theorem d6_bite_quint_mul_exact5 already covers the family;
   the pin fixes the (2,2,2,2,2) coordinate. *)
Lemma d6_bite_quint_value_4 :
  (Dodd 4 + q 4) ^ 5 = 32 * 105681 ^ 5 /\ Z.odd (105681 ^ 5) = true.
Proof. split; vm_compute; reflexivity. Qed.

(* The LF four-fold product pinned at (j1,j2,j3,j4) = (2,3,4,5): the
   product reads exactly 2^30 * odd with odd core W =
   767190600643939411135365675 (= 2^30 = 1073741824 times the core).
   Qed-sealed. Next verifiable action: none - the exact theorem
   d6_lf_quad_mul_exact4 already covers the family; the pin fixes the
   (2,3,4,5) coordinate. *)
Lemma d6_lf_quad_value_4_8_16_32 :
  LF 1 1 4 * LF 1 1 8 * LF 1 1 16 * LF 1 1 32
  = 1073741824 * 767190600643939411135365675 /\
  Z.odd 767190600643939411135365675 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* ===== *) (* Section 8. One-face summary of the sixth consumption layer (theorem level). *)

(* One-face summary: every conjunct is machine-proven above or consumed
   from layer 5 by name. *)
Theorem d6_summary :
  ((forall j1 j2 j3 j4 : nat,
      (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat ->
      exists w : Z,
        LF 1 1 (2 ^ Z.of_nat j1) * LF 1 1 (2 ^ Z.of_nat j2)
        * LF 1 1 (2 ^ Z.of_nat j3) * LF 1 1 (2 ^ Z.of_nat j4)
        = 2 ^ Z.of_nat (Nat.add (Nat.add (Nat.add (Nat.add j1 j2) j3) j4) 16)
          * w /\ Z.odd w = true) /\
   (forall j1 j2 j3 j4 j5 : nat,
      (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat ->
      (2 <= j5)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1))
        * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2))
        * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
        * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4))
        * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5))
        = 32 * w /\ Z.odd w = true) /\
   (forall j j' j'' : nat,
      (2 <= j)%nat -> (2 <= j')%nat -> (2 <= j'')%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j))
        * (Dodd (2 ^ Z.of_nat j'') + q (2 ^ Z.of_nat j''))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 6) * w /\ Z.odd w = true) /\
   (forall j j' j'' jx : nat,
      (2 <= j)%nat -> (2 <= j')%nat -> (2 <= j'')%nat -> (2 <= jx)%nat ->
      exists w : Z,
        (Dodd (2 ^ Z.of_nat j) + q (2 ^ Z.of_nat j))
        * (Dodd (2 ^ Z.of_nat j'') + q (2 ^ Z.of_nat j''))
        * (Dodd (2 ^ Z.of_nat jx) + q (2 ^ Z.of_nat jx))
        * LF 1 1 (2 ^ Z.of_nat j')
        = 2 ^ Z.of_nat (Nat.add j' 7) * w /\ Z.odd w = true) /\
   (forall j : nat, (13 <= j)%nat -> (j <= 24)%nat ->
      v2d 28%nat (LF 1 1 (2 ^ Z.of_nat j)) = Nat.add j 4) /\
   (forall m : Z, Z.odd m = false ->
      v2d 8%nat (q (128 * m + 15)) = 7%nat) /\
   (forall m : Z, Z.odd m = true ->
      v2d 8%nat (q (128 * m + 15)) = 8%nat)).
Proof.
  split; [intros j1 j2 j3 j4 H1 H2 H3 H4;
          apply (d6_lf_quad_mul_exact4 j1 j2 j3 j4 H1 H2 H3 H4)|].
  split; [intros j1 j2 j3 j4 j5 H1 H2 H3 H4 H5;
          apply (d6_bite_quint_mul_exact5 j1 j2 j3 j4 j5 H1 H2 H3 H4 H5)|].
  split; [intros j j' j'' H1 H2 H3;
          apply (d6_bite2_lf_cross_exact j j' j'' H1 H2 H3)|].
  split; [intros j j' j'' jx H1 H2 H3 H4;
          apply (d6_bite3_lf_cross_exact j j' j'' jx H1 H2 H3 H4)|].
  split; [intros j H1 H2; apply (d6_doubling_exact_j13_j24 j H1 H2)|].
  split; [intros m H1; apply (d6_bare15_128_even_m_exact7 m H1)|].
  intros m H1. apply (d6_bare15_128_odd_m_cap8 m H1).
Defined.

(* ===== *) (* Section 9. Residual bookkeeping (E-a anchor, the honest close). *)

(* What this module does NOT deliver: any digit face of the +-1 gate
   family, and any claim about the normality of pi. The conditional
   bridge through bbp16_pending_face (campaign gap GAP-13a, the open
   level-5 Bailey-Crandall wall) is not built, so the valuation layer
   delivered here stays valuation only.
   Layering ledger:
   - THEOREM level (proven faces): d6_odd_mul_odd5, d6_pow_rung_mul4,
     d6_lf_quad_mul_exact4, d6_bite_quint_mul_exact5,
     d6_bite2_lf_cross_exact, d6_bite3_lf_cross_exact,
     d6_doubling_exact_j13_j24, d6_bare15_128_split,
     d6_bare15_128_core_even_on_odd_m,
     d6_bare15_128_core_odd_on_even_m, d6_bare15_128_even_m_exact7,
     d6_bare15_128_odd_m_cap8, d6_summary.
   - PILOT READING level (pinned per-coordinate machine readings,
     Qed-sealed): d6_doubling_profile_cap28_j13_j24,
     d6_bare15_128_deep_pins, d6_bite_quint_value_4,
     d6_lf_quad_value_4_8_16_32.
   - OPEN-QUESTION level (comment only, never a statement face): none cast.
     The bare 15[128] odd-m walk beyond the cap-8 face stays open: the
     probe window reads 9/8/10/8/9/8/12 at m = 1/3/5/7/9/11/13,
     non-uniform, and no uniform depth formula is claimed. Next
     verifiable action: probe v2(30720a^2+34471a+9670) with python -I.
   - PROGRAM level (direction, not a claim): remaining directions are
     the five-fold LF face (exponent sum + 20, identical two-witness
     form), the general-n bites-times-LF family face (recursive
     statement over a bite list), and the same form at the LF-side
     quintuple (sum + 20). Next verifiable action: cast the five-fold
     LF face by the d6_lf_quad_mul_exact4 form.
   Zero normality language anywhere; no open question is discharged beyond
   the consumed ones, lifted, or claimed as a face. *)
